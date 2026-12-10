import Mathlib

/- Insertion and depth definitions adapted from TrureTuring's IterationDepthNoGap module. -/

private def hughesPairOutput {α : Type*}
    (pieces : List (List α × List α)) (tail : List α) : List α :=
  (pieces.map (fun p => p.1 ++ p.2)).flatten ++ tail

private def hughesBaseWord {α : Type*}
    (pieces : List (List α × List α)) (tail : List α) : List α :=
  (pieces.map Prod.fst).flatten ++ tail

private def hughesSourceWord {α : Type*} (pieces : List (List α × List α)) : List α :=
  (pieces.map Prod.snd).flatten

/-- Literal insertion of degree k with empty factors allowed. -/
def hughesFixedDegreeInsertion {α : Type*} (k : Nat) (A B : Set (List α)) :
    Set (List α) :=
  {w | ∃ pieces : List (List α × List α), pieces.length = k ∧
      ∃ tail : List α, hughesBaseWord pieces tail ∈ B ∧ hughesSourceWord pieces ∈ A ∧
        hughesPairOutput pieces tail = w}

/-- Repeat insertion at the same degree, starting with B at stage zero. -/
def hughesFixedDegreeIterate {α : Type*} (k : Nat) (A B : Set (List α)) :
    Nat → Set (List α)
  | 0 => B
  | m + 1 => hughesFixedDegreeInsertion k A (hughesFixedDegreeIterate k A B m)

def hughesAppearsAt {α : Type*} (A B : Set (List α)) (w : List α) (m : Nat) : Prop :=
  ∃ k, 0 < k ∧ w ∈ hughesFixedDegreeIterate k A B m

def hughesHasIterationDepth {α : Type*} (A B : Set (List α)) (w : List α) (m : Nat) :
    Prop :=
  hughesAppearsAt A B w m ∧ ∀ n < m, ¬ hughesAppearsAt A B w n

def hughesIterationDepthSpectrum {α : Type*} (A B : Set (List α)) : Set Nat :=
  {m | ∃ w, hughesHasIterationDepth A B w m}

/-- Every natural number up to an attained minimum depth is also attained. -/
def wishpool_target_prop : Prop :=
  ∀ (α : Type) (A B : Set (List α)) (r : Nat),
    r ∈ hughesIterationDepthSpectrum A B → ∀ q ≤ r, q ∈ hughesIterationDepthSpectrum A B
