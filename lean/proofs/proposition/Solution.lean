-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S1.Words.IterationDepthNoGap

open D5.S1.Words.IterationDepthNoGap

theorem wishpool_solution : wishpool_target_prop := by
  intro α A B r hr q hq
  change r ∈ iterationDepthSpectrum A B at hr
  change q ∈ iterationDepthSpectrum A B
  have hrAtZero : r ∈ iterationDepthSpectrumAt closedSourceZero A B :=
    ⟨r, hr, rfl⟩
  obtain ⟨m, hm, hqm⟩ :=
    D5.S1.Words.IterationDepthNoGap.result α A B r hrAtZero q hq
  change q = m + 0 at hqm
  rw [Nat.add_zero] at hqm
  subst q
  exact hm
