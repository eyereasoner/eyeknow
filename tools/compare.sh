#!/bin/bash
# Write the answers of eye for the examples, the reference of the tests, and
# the times of eye, eyemind (if it is next to eyeknow) and eyeknow: the median
# of three runs, in ms.
cd "$(dirname "$0")/../examples" || exit 1
one() { local s=$(date +%s%N); "$@" > /tmp/eyeknow.$$ 2>/dev/null; local r=$?; [ $r = 0 ] && echo $(( ($(date +%s%N) - s) / 1000000 )) || echo "exit $r"; }
ms() { for i in 1 2 3; do one "$@"; done | sort -n | sed -n 2p; }
printf '| Example | eye | eyemind | eyeknow |\n| --- | ---: | ---: | ---: |\n'
for f in $(ls *.n3 | grep -v '\.query\.n3\|\.answer\.n3'); do
  n=${f%.n3}; q=(); [ -f $n.query.n3 ] && q=(--query $n.query.n3)
  # Without a question eye passes on only what is new, or answers the questions in the file.
  p=(); [ -f $n.query.n3 ] || grep -q impliesAnswer $f || p=(--pass-only-new)
  a=$(ms eye --quiet --nope $f "${q[@]}" "${p[@]}"); [[ $a = exit* ]] || mv /tmp/eyeknow.$$ $n.answer.n3
  m=-; [ -f ../../eyemind/bin/eyemind.js ] && m=$(ms timeout 60 node ../../eyemind/bin/eyemind.js $f ${q[1]})
  echo "| $n | $a | $m | $(ms node ../eyeknow.js $f "${q[@]}") |"
done
rm -f /tmp/eyeknow.$$
