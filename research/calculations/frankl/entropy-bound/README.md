# Partial results on Frankl’s conjecture

[Proof outline, attribution, exact statements and replay](entropy/port/README.md)

The main bound for general union-closed families containing a nonempty
set is strictly greater than **801/2000**. For bounded-size families the
[large](entropy/port/MarginLarge.lean) and [small](entropy/port/MarginSmall.lean)
tables give stronger results, including above **0.405** through 8.4 × 10^55
rows, **0.41** through 4.4 × 10^20 rows and **0.425** through 51,000 rows.
The size count includes the empty set. A [uniform logarithmic
correction](entropy/port/MarginRate.lean) applies for log m ≥ 100. Several
density conditions give the full **1/2** conclusion. The unrestricted
conjecture is open.

The files under `entropy/bridge` give the conditional amplification
lemmas and the structural inputs are under `structure`. The certificate
in `entropy/port` discharges the required posterior inequality and
strengthens the amplification bound. See the [notice](entropy/port/NOTICE)
and [license](entropy/port/LICENSE) for third-party provenance.
