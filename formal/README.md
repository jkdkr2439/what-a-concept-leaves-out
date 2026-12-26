# Lean verification guide

The standalone source [Kant.lean](Kant.lean) imports Std and pins Lean 4.27.0 in [lean-toolchain](lean-toolchain). The proofs use ordinary Lean tactics and kernel reduction for closed examples. They do not read the Python output. Rechecking needs only the installed, pinned Lean toolchain.

Inside this directory run `lean -DwarningAsError=true Kant.lean`. Alternatively, from the project root run `python verify_lean.py` to regenerate the [audit](../output/checks/lean.json), [full dependency log](../output/checks/lean.log) and [theorem index with line numbers](../output/checks/theorems.csv). The SHA-256 digest covers the exact source bytes.

## Claim map

All names below are relative to the namespace `Perspective`. Helper lemmas are listed in the theorem index. The count of named theorems includes those helpers.

| Paper | Main declarations | Formal meaning |
|---|---|---|
| (1)–(2) | unique_at, factorization | The first claim uses an inhabited fibre. The rule in Proposition 1 is defined on attained records. Histories already satisfy the background restrictions. |
| (3), (11)–(12) | aggregate, finite_risk, value_nonnegative, value_zero_iff, Checks.two_by_two | Summing cell contributions reproduces blind loss when each signal is included once. The zero-value characterization applies to arbitrary finite rational loss tables with a fixed nonempty action menu. Zero-mass cells pose no problem. |
| Table 1 and joint use | Classroom.table_one, Classroom.joint_value | The four histories, uniform and linked priors, acquisition fee and binary loss are evaluated exactly. |
| (4) | Gates.recall_counterexample, Gates.recall_repaired, Gates.memory_split | Lost registration can mimic lost retention. Under intact registration and retrieval the product equals retention. |
| (5) | Gates.opportunity_closed, Gates.archive_split, Gates.selective_records, Gates.other_gates, Checks.constrained_gate | A zero factor masks the target on the full product. Requiring opportunity for all capable persons can eliminate the counterexample in the two-factor model. |
| (6) | Political.motives, Political.reward_only, Political.disinterest, Political.third_motive, Checks.third_motive_conservative | Ruling out gain works within the two-motive rule. A third sufficient motive defeats the extension while leaving the old rule intact when absent. |
| Franchise and (7) | Political.franchise, Political.threshold, Political.break_even, Political.example_costs, Political.zero_cost_fails | Eligibility under an extra binary condition and the threshold for positive total cost. Lean defines division by zero on rationals. The zero-cost example concerns that convention only. |
| (8)–(9) | separation, sufficient_superset, delete_criterion, deterministic_reuse | Any conflicting pair must have a surviving separator. Quantifying over ordered pairs is equivalent here because disagreement and separation are symmetric. |
| (10), Table 3 | Gates.vector_membership, Gates.vectors_nodup, Gates.pair_membership, Gates.pair_nodup, Gates.pair_count, Gates.table_three | For n other gates, all binary vectors occur once. Each conflict has a unique orientation from target zero to one. The length is 2^n times (2^n minus one). |
| Table 4 | Classroom.dependent_zero_gain, Classroom.loss_switch, Checks.mass_seven | The changed probabilities, both loss tables and the lower bound on total positive integer weight under strict same-side preference for class one and different odds. |
| (13)–(14) | Classroom.recover, Classroom.subsets, Classroom.parallel_deletion_fails, Classroom.schedule_changes_role, Checks.redundant_copies | All subsets are characterised. The timetable becomes essential after removal of the direct test. Single-deletion tests do not certify a batch deletion. |
| (15) | Trace.recoding, Trace.merge_onset, Trace.unique_onset | Deterministic recoding preserves equality. For a fixed pair agreeing at the end of a finite sequence, persistent agreement gives exactly one first index of agreement. The output type can vary by stage. |
| Figure 4 | Gates.failure_at_entry, Political.loss_in_summary | The two memory cases differ in retention but agree at the first record. Two eligibility cases differ initially and agree after the summary. |

## Reading a trace

The index in (15) is relative to the first record the analyst chose to inspect. Zero means that a distinction is already missing there. A positive index identifies the transition that merged the two histories. The theorem also covers a one-record sequence. It requires persistence only for the specified pair. If fresh evidence separates the histories again, the result need not apply across that step.

The two worked proofs establish that the target differs as well as checking the onset index. In the eligibility example the first record is a pair of bits and the summary retains only its first bit. The [six deletion traces](../output/checks/deletion_traces.csv) are Python enumerations. Lean checks the underlying subset criterion and the change in the timetable’s role.

## What remains outside the formalization

The proofs take the analyst’s variables, possible histories and record maps as inputs. They cannot establish that all relevant causes were recognised, or infer why a reader omitted a condition. The decision results use a fixed action set, finite deterministic signals and exact rational values. The paper's conditional historical examples remain interpretations. No theorem asserts anything about the real frequency of a state, the actual motives of a human being, or which political criteria should be justified.

The search in [counterexamples.py](../counterexamples.py) enumerates labelled positive integer tables. It does not deduplicate rescaled copies. Python checks the enumeration totals independently. The Lean file proves the two-action criterion, its general finite-menu counterpart and the selected exact examples. It does not certify the Python interpreter or the PDF layout.
