"""A finite illustration of the signed identity in the paper, using only Python."""
from itertools import combinations, product


def even_collisions(words):
    return int(sum(left == right for left, right in combinations(words, 2)) % 2 == 0)


def signed_sum(words, alphabet):
    m = len(words)
    tagged = [(0, x) for x in words]
    total = 0
    for candidates in combinations(alphabet, m):
        for selected in product((False, True), repeat=m):
            extra = [
                (0, candidates[j]) if keep else (1, j)
                for j, keep in enumerate(selected)
            ]
            total += (-1) ** sum(selected) * even_collisions(tagged + extra)
    return total


if __name__ == "__main__":
    for m, alphabet in [(2, range(4)), (4, range(5))]:
        for words in product(alphabet, repeat=m):
            expected = 2 ** (m - 1) if len(set(words)) == m else 0
            if signed_sum(words, alphabet) != expected:
                raise ValueError(f"Unexpected signed sum for {words}")
        print(f"Verified the identity on all {len(alphabet) ** m} lists of length {m}.")
    for words in [(0, 1, 2, 3), (0, 0, 1, 1)]:
        print(f"{words}: even-collision bit {even_collisions(words)}, signed sum {signed_sum(words, range(5))}")
