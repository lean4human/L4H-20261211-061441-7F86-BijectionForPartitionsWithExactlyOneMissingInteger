import Mathlib

def wishpool_target_prop : Prop :=
  ∀ n : ℕ,
    let OneGap := {p : Nat.Partition n //
      ((Finset.Ico 1 (p.parts.toFinset.sup id)).filter
        (fun r => p.parts.count r = 0)).card = 1}
    let OneDouble := {p : Nat.Partition n //
      ∃ r : ℕ, 0 < r ∧ p.parts.count r = 2 ∧
        ∀ s : ℕ, s ≠ r → p.parts.count s ≤ 1}
    Nonempty {e : OneGap ≃ OneDouble //
      (∀ p : OneGap, (e p).1 = p.1.conjugate) ∧
      (∀ p : OneDouble, (e.symm p).1 = p.1.conjugate)}
