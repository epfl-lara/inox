#!/usr/bin/env bash
# update-solver.sh SOLVER VERSION: repins SOLVER in ../solvers.json to the GitHub release of
# VERSION, with the URLs and SHA-256 digests of the release API. Requires curl and jq.
set -euo pipefail
manifest="$(cd "$(dirname "$0")/.." && pwd)/solvers.json"
[[ $# == 2 ]] || { echo "Usage: $0 SOLVER VERSION" >&2; exit 1; }
solver=$1 new=$2
old=$(jq -er --arg s "$solver" '.[$s].version' "$manifest") ||
  { echo "No solver $solver in $manifest" >&2; exit 1; }
# All platforms of a solver come from the same release: its tag is in any of their URLs.
url=$(jq -er --arg s "$solver" '[.[$s].platforms[].url][0]' "$manifest")
[[ $url =~ ^https://github.com/([^/]+/[^/]+)/releases/download/([^/]+)/ ]] ||
  { echo "Not a GitHub release URL: $url" >&2; exit 1; }
repo=${BASH_REMATCH[1]} tag=${BASH_REMATCH[2]//$old/$new}
release=$(curl -fsSL ${GITHUB_TOKEN:+-H "Authorization: Bearer $GITHUB_TOKEN"} \
  "https://api.github.com/repos/$repo/releases/tags/$tag") || { echo "No release $tag in $repo" >&2; exit 1; }
trap 'rm -f "$manifest.tmp"' EXIT
# An asset matches the pinned one with the version replaced, up to the glibc or macOS version
# in z3's names. Its archive member keeps the path under the archive's top directory.
jq --arg s "$solver" --arg old "$old" --arg new "$new" --argjson release "$release" '
  def stem: sub("(?<k>glibc|osx)-[0-9.]+"; "\(.k)-*");
  .[$s].version = $new |
  .[$s].platforms |= map_values(
    (.url | split("/") | last) as $file |
    [$release.assets[] | select(.name | stem == ($file | gsub($old; $new) | stem))] as $found |
    if ($found | length) != 1 then error("\($s) \($new): \($found | length) release assets match the pinned \($file)")
    elif ($found[0].digest // "" | startswith("sha256:") | not) then error("\($found[0].name): the release API has no SHA-256 digest for it")
    else {url: $found[0].browser_download_url, sha256: ($found[0].digest | ltrimstr("sha256:")),
          member: (.member | if . then ($found[0].name | rtrimstr(".zip")) + "/" + (split("/")[1:] | join("/")) else . end)}
    end)
' "$manifest" | jq -r '
  # The layout of solvers.json: one line per field, and one line per platform.
  [to_entries[] | (["  \(.key | tojson): {"]
    + [.value | to_entries[] | select(.key != "platforms") | "    \(.key | tojson): \(.value | tojson),"]
    + ["    \"platforms\": {",
       ([.value.platforms | to_entries[] | "      \(.key | tojson): \(.value | tojson)"] | join(",\n")),
       "    }", "  }"]) | join("\n")]
  | "{\n" + join(",\n") + "\n}"
' > "$manifest.tmp"
# A new release can be built for a newer glibc or macOS: the systems of the old pin may not run it.
jq -r --arg s "$solver" --slurpfile pinned "$manifest.tmp" '
  def system: .url | split("/") | last | capture("(?<v>(glibc|osx)-[0-9]+(\\.[0-9]+)*)").v;
  .[$s].platforms | to_entries[] | (.value | system) as $old |
  ($pinned[0][$s].platforms[.key] | system) as $new | select($new != $old) |
  "Warning: \(.key) now requires \($new) (it was \($old))"
' "$manifest" >&2
mv "$manifest.tmp" "$manifest"
echo "Pinned $solver $new; check with scripts/fetch-solvers.sh"
