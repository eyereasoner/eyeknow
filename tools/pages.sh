#!/usr/bin/env bash
# Write the website into a folder: the README and the paper, as GitHub renders
# them. (Jekyll would take the {{ }} of a rule for its own.)
#
#     tools/pages.sh _site
set -euo pipefail
out="$(realpath -m "${1:?usage: $0 FOLDER}")"
cd "$(dirname "$0")/.."
repository=https://github.com/eyereasoner/eyeknow
mkdir -p "$out"
cp assets/* "$out/"

page() { # markdown file, page
  local title; title="$(sed -n '1s/^# //p' "$1")"
  {
    sed "s|TITLE|$title|g; s|<a href=\"$2\"|& aria-current=\"page\"|" tools/page.html
    # Links to other files go to the repository.
    sed 1d "$1" | sed -E "s#\]\(PAPER\.md\)#](paper.html)#g; s#\]\((examples|src|tools)/#](${repository}/blob/main/\1/#g" |
      gh api markdown -F text=@- -f mode=markdown
    echo '</article></body></html>'
  } > "$out/$2"
}
page README.md index.html
page PAPER.md paper.html
