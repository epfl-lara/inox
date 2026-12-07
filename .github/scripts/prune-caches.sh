#!/usr/bin/env bash
# Deletes the caches of main that a newer cache of main supersedes.
#
# A push to main saves its Lake build under a key of its own (the prefix, then
# the commit), and pull requests restore the newest of them by the prefix
# alone. The older ones are never restored again, but they stay until GitHub
# evicts them, which it does only once the repository holds more than 10 GB,
# and then least recently used first: about 20 builds of the proofs (over
# 200 MB each) pile up and can evict the Lake packages (3 GB), whose
# rebuild takes most of an hour.
#
# Usage: prune-caches.sh <prefix> <key>
# Deletes the caches of refs/heads/main whose key starts with <prefix> and that
# were created before the cache <key>, which this run saved. A cache that a
# later push saved meanwhile is left alone. Fails silently: a cache that isn't
# deleted is only evicted later.
#
# Inputs, from the environment: GH_TOKEN (with actions: write) and
# GITHUB_REPOSITORY.
set -uo pipefail

prefix=$1
key=$2
repo="repos/$GITHUB_REPOSITORY"

caches=$(gh api -X GET "$repo/actions/caches" -f ref=refs/heads/main -f key="$prefix" \
  -f sort=created_at -f direction=desc -F per_page=100 \
  --jq '.actions_caches[] | "\(.id) \(.key)"') || {
  echo "Couldn't list the caches."
  exit 0
}

# Newest first: delete what comes after this run's cache.
seen=false
while read -r id name; do
  [ -n "$id" ] || continue
  if [ "$name" = "$key" ]; then
    seen=true
  elif [ "$seen" = true ]; then
    if gh api -X DELETE "$repo/actions/caches/$id" --silent; then
      echo "Deleted $name"
    else
      echo "Couldn't delete $name"
    fi
  fi
done <<< "$caches"

if [ "$seen" != true ]; then
  echo "Found no cache $key, so deleted nothing."
fi
exit 0
