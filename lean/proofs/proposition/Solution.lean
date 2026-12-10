-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S1.Words.IterationDepthNoGap

open D5.S1.Words.IterationDepthNoGap

private theorem hughesFixedDegreeInsertion_eq {α : Type} (k : Nat)
    (A B : Set (List α)) :
    hughesFixedDegreeInsertion k A B = fixedDegreeInsertion k A B := by
  with_unfolding_all rfl

private theorem hughesFixedDegreeIterate_eq {α : Type} (k : Nat)
    (A B : Set (List α)) (m : Nat) :
    hughesFixedDegreeIterate k A B m = fixedDegreeIterate k A B m := by
  induction m with
  | zero => simp only [hughesFixedDegreeIterate, fixedDegreeIterate]
  | succ m ih =>
    simp only [hughesFixedDegreeIterate, fixedDegreeIterate, ih, hughesFixedDegreeInsertion_eq]

private theorem hughesIterationDepthSpectrum_eq {α : Type} (A B : Set (List α)) :
    hughesIterationDepthSpectrum A B = iterationDepthSpectrum A B := by
  simp only [hughesIterationDepthSpectrum, iterationDepthSpectrum,
    hughesHasIterationDepth, hasIterationDepth, hughesAppearsAt, appearsAt,
    hughesFixedDegreeIterate_eq]

theorem wishpool_solution : wishpool_target_prop := by
  intro α A B r hr q hq
  rw [hughesIterationDepthSpectrum_eq] at hr ⊢
  have hrAtZero : r ∈ iterationDepthSpectrumAt closedSourceZero A B :=
    ⟨r, hr, rfl⟩
  obtain ⟨m, hm, hqm⟩ :=
    D5.S1.Words.IterationDepthNoGap.result α A B r hrAtZero q hq
  change q = m + 0 at hqm
  rw [Nat.add_zero] at hqm
  subst q
  exact hm
