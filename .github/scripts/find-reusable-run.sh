#!/usr/bin/env bash
# Finds a passing pull request run that a push to main can reuse instead of
# running the same tests again.
#
# A pull request build tests the merge of the pull request into main. When the
# pull request is up to date with main and squash-merged, the commit that it
# pushes to main has the same Git tree as that merge, so the tests of the pull
# request's last build already tested it. Each workflow that can be reused
# uploads, from a passing pull request build, an artifact named
#
#   ci-passed-pr-<pull request number>-<tested tree>
#
# This script looks for that artifact for the pull request that GITHUB_SHA
# merged and the tree of GITHUB_SHA, and checks that it comes from a completed,
# successful run of the calling workflow on the pull request's final head. Any
# other case (a push without a pull request, a merge commit, a pull request
# that wasn't up to date, a failed or expired run) finds nothing, and the push
# runs the tests.
#
# Inputs, from the environment: GH_TOKEN, GITHUB_REPOSITORY, GITHUB_SHA,
# GITHUB_WORKFLOW_REF (as set in GitHub Actions).
#
# Writes `run-id` (the run to reuse, or nothing) to $GITHUB_OUTPUT, or prints it.
set -euo pipefail

out="${GITHUB_OUTPUT:-/dev/stdout}"
repo="repos/$GITHUB_REPOSITORY"

# The pull request that GITHUB_SHA merged into main.
pr=$(gh api --paginate "$repo/commits/$GITHUB_SHA/pulls" |
  jq -cs --arg sha "$GITHUB_SHA" --arg repo "$GITHUB_REPOSITORY" '
    [.[][] | select(.merged_at != null and .merge_commit_sha == $sha
      and .base.ref == "main" and .base.repo.full_name == $repo
      and .head.repo.id != null) | {number, head_sha: .head.sha, head_repo_id: .head.repo.id}]
    | if length == 1 then .[0] else empty end')
if [ -z "$pr" ]; then
  echo "No pull request merged as $GITHUB_SHA."
  exit 0
fi
number=$(jq -er '.number' <<< "$pr")

tree=$(gh api "$repo/git/commits/$GITHUB_SHA" --jq '.tree.sha')
[[ "$tree" =~ ^[0-9a-f]{40}$ ]] || { echo "::error::Unexpected tree '$tree' for $GITHUB_SHA"; exit 1; }
artifact="ci-passed-pr-$number-$tree"
runs=$(gh api --method GET --paginate "$repo/actions/artifacts" -f name="$artifact" \
  --jq '.artifacts[] | select(.expired == false) | .workflow_run.id // empty')
if [ -z "$runs" ]; then
  echo "No passing build of pull request #$number tested the tree $tree."
  exit 0
fi

# GitHub can leave pull_requests empty on the runs of pull requests from forks:
# then the run's head repository and commit identify the pull request.
workflow=${GITHUB_WORKFLOW_REF#"$GITHUB_REPOSITORY/"}
while IFS= read -r run; do
  match=$(gh api "$repo/actions/runs/$run" |
    jq -r --argjson pr "$pr" --arg workflow "${workflow%@*}" '
      select((.path | split("@")[0]) == $workflow and .event == "pull_request"
        and .status == "completed" and .conclusion == "success"
        and .head_sha == $pr.head_sha and .head_repository.id == $pr.head_repo_id
        and ((.pull_requests | length) == 0
          or any(.pull_requests[]; .number == $pr.number))) | .id // empty')
  if [ -n "$match" ]; then
    echo "Pull request #$number passed in run $match, which tested the tree $tree."
    echo "run-id=$match" >> "$out"
    exit 0
  fi
done <<< "$runs"
echo "No passing run of this workflow on the last commit of pull request #$number tested the tree $tree."
