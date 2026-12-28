"""Find the first collision for a proposed summary of a history."""
from itertools import permutations
from check import direct
from enumerate_gf import append

for n in range(2, 8):
    examples = {}
    for w in permutations(range(1, n+1)):
        i, j = direct(w)
        for b in range(w[-1]+1, n+1):
            key = n, w[-1], i, j, b
            v = append(w, b)
            result = direct(v)
            if key in examples and examples[key][-1] != result:
                print("length, last, I, J, appended rank:", key)
                print("input, output, new pair:", examples[key])
                print("input, output, new pair:", (w, v, result))
                raise SystemExit(0)
            examples[key] = w, v, result
raise SystemExit("no example within the bound")
