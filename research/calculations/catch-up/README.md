# Obstacles to a pairing strategy for Catch-Up

The conjecture concerns the set $\{1,\ldots,N\}$ when the total sum is even. In trying to induct by removing adjacent pairs, we tested a stronger assertion. If the remaining set is a union of disjoint pairs consisting of consecutive integers, and the current player's deficit is the parity of the remaining sum, must the position be a draw?

Both directions fail. With the following pairs and deficit one, every first choice loses under optimal play.

$$
(21,22), (24,25), (30,31), (34,35), (38,39).
$$

With deficit zero and the following pairs, taking 15 wins and every other opening loses.

$$
(14,15), (34,35), (37,38), (45,46), (50,51), (60,61).
$$

Run `python3 verify.py` with Python 3.9 or later. Each option uses the same player's value if still behind, and the negative of the opponent's value after catching up. The evaluator takes the maximum, with 1 for a win, 0 for a draw and −1 for a loss. A C++ search found the positions and the Python recurrence checks them independently. Neither example is an interval. The Frontier statement remains open.
