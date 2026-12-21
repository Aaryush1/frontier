# Partial results on Frankl’s conjecture

[Proof outline, attribution, exact statements and replay](entropy/port/README.md)

The main bound for general union-closed families containing a nonempty
set is strictly greater than **801/2000**. The [bounded-size
theorems](entropy/port/DeleteThresholds.lean) give stronger results, including
above **0.405** through 1.4 × 10^32 rows and above **0.409** through 1.2
billion rows. The size count includes the empty set. Several density conditions
give the full **1/2** conclusion. The unrestricted conjecture is open.

The files under `entropy/bridge` give the conditional amplification
lemmas and the structural inputs are under `structure`. The certificate
in `entropy/port` discharges the required posterior inequality and
strengthens the amplification bound. See the [notice](entropy/port/NOTICE)
and [license](entropy/port/LICENSE) for third-party provenance.
