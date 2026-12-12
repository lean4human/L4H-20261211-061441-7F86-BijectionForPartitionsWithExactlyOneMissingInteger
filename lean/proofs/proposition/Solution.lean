import Target

open YoungDiagram

private theorem Ferrers.parts_eq_rows {n : ℕ} (p : Nat.Partition n) :
    p.parts = ((YoungDiagram.ofPartition p).rowLens : Multiset ℕ) := by
  simp

private theorem Ferrers.parts_eq_columns {n : ℕ} (p : Nat.Partition n) :
    p.conjugate.parts = ((YoungDiagram.ofPartition p).transpose.rowLens : Multiset ℕ) :=
  rfl

private theorem Ferrers.width {n : ℕ} (p : Nat.Partition n) :
    p.parts.toFinset.sup id = (YoungDiagram.ofPartition p).rowLen 0 := by
  let μ := YoungDiagram.ofPartition p
  rw [parts_eq_rows]
  change (μ.rowLens : Multiset ℕ).toFinset.sup id = μ.rowLen 0
  apply le_antisymm
  · apply Finset.sup_le
    intro r hr
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp (show r ∈ μ.rowLens from by simpa only [Multiset.mem_toFinset, Multiset.mem_coe] using hr)
    exact μ.rowLen_anti 0 i (Nat.zero_le i)
  · by_cases h : 0 < μ.rowLen 0
    · have hc : 0 < μ.colLen 0 := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr h)
      have hr : μ.rowLen 0 ∈ μ.rowLens :=
        List.mem_map.mpr ⟨0, List.mem_range.mpr hc, rfl⟩
      exact Finset.le_sup (f := id) (b := μ.rowLen 0)
        (Multiset.mem_toFinset.mpr hr)
    · rw [Nat.eq_zero_of_not_pos h]
      exact Nat.zero_le _

private theorem Ferrers.corner (μ : YoungDiagram) {r : ℕ} (hr : r ∈ μ.rowLens) :
    0 < μ.colLen (r - 1) ∧ μ.rowLen (μ.colLen (r - 1) - 1) = r := by
  have hpos := μ.pos_of_mem_rowLens _ hr
  obtain ⟨i, _, hi⟩ := List.mem_map.mp hr
  have hcell : (i, r - 1) ∈ μ := mem_iff_lt_rowLen.mpr (by omega)
  have hlt := mem_iff_lt_colLen.mp hcell
  constructor
  · omega
  · apply le_antisymm
    · exact (μ.rowLen_anti i (μ.colLen (r - 1) - 1) (by omega)).trans (Nat.le_of_eq hi)
    · have hcell' : (μ.colLen (r - 1) - 1, r - 1) ∈ μ :=
        mem_iff_lt_colLen.mpr (by omega)
      have hlen := mem_iff_lt_rowLen.mp hcell'
      omega

private theorem Ferrers.corner_mem (μ : YoungDiagram) {r : ℕ} (hr : r ∈ μ.rowLens) :
    μ.colLen (r - 1) ∈ μ.transpose.rowLens := by
  have hpos := μ.pos_of_mem_rowLens _ hr
  obtain ⟨i, _, hi⟩ := List.mem_map.mp hr
  have h : r - 1 < μ.rowLen 0 := by
    have hmono := μ.rowLen_anti 0 i (Nat.zero_le i)
    omega
  apply List.mem_map.mpr
  exact ⟨r - 1, List.mem_range.mpr (by simpa using h), by simp⟩

private theorem Ferrers.distinct_count {n : ℕ} (p : Nat.Partition n) :
    p.parts.toFinset.card = p.conjugate.parts.toFinset.card := by
  classical
  let μ := YoungDiagram.ofPartition p
  rw [parts_eq_rows, parts_eq_columns]
  refine Finset.card_bij'
    (fun r _ => μ.colLen (r - 1)) (fun r _ => μ.transpose.colLen (r - 1))
    ?_ ?_ ?_ ?_
  · intro r hr
    simpa only [Multiset.mem_toFinset, Multiset.mem_coe] using
      Ferrers.corner_mem μ (by simpa only [Multiset.mem_toFinset, Multiset.mem_coe] using hr)
  · intro r hr
    simpa only [Multiset.mem_toFinset, Multiset.mem_coe, transpose_transpose] using
      Ferrers.corner_mem μ.transpose (by simpa only [Multiset.mem_toFinset, Multiset.mem_coe] using hr)
  · intro r hr
    simpa using (Ferrers.corner μ (r := r) (by simpa only [Multiset.mem_toFinset, Multiset.mem_coe] using hr)).2
  · intro r hr
    simpa using (Ferrers.corner μ.transpose (r := r) (by simpa only [Multiset.mem_toFinset, Multiset.mem_coe] using hr)).2

private theorem Ferrers.length_conjugate {n : ℕ} (p : Nat.Partition n) :
    p.conjugate.parts.card = p.parts.toFinset.sup id := by
  rw [parts_eq_columns, width]
  simp

private theorem Ferrers.gaps {n : ℕ} (p : Nat.Partition n) :
    ((Finset.Ico 1 (p.parts.toFinset.sup id)).filter (fun r => p.parts.count r = 0)).card =
      p.parts.toFinset.sup id - p.parts.toFinset.card := by
  classical
  let W := p.parts.toFinset.sup id
  have heq : (Finset.Ico 1 W).filter (fun r => p.parts.count r = 0) =
      Finset.Icc 1 W \ p.parts.toFinset := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_sdiff, Finset.mem_Icc,
      Multiset.mem_toFinset, Multiset.count_eq_zero]
    have htop : W ≠ 0 → W ∈ p.parts := by
      intro hne
      have hw : p.parts.toFinset.Nonempty := by
        by_contra he
        change p.parts.toFinset.sup id ≠ 0 at hne
        rw [Finset.not_nonempty_iff_eq_empty.mp he] at hne
        simp at hne
      obtain ⟨j, hj, hjW⟩ := Finset.exists_mem_eq_sup p.parts.toFinset hw id
      change W = j at hjW
      rw [hjW]
      exact Multiset.mem_toFinset.mp hj
    constructor
    · rintro ⟨⟨h₁, h₂⟩, hm⟩
      exact ⟨⟨h₁, h₂.le⟩, hm⟩
    · rintro ⟨⟨h₁, h₂⟩, hm⟩
      refine ⟨⟨h₁, lt_of_le_of_ne h₂ ?_⟩, hm⟩
      rintro rfl
      exact hm (htop (by omega))
  change ((Finset.Ico 1 W).filter _).card = _
  rw [heq, Finset.card_sdiff_of_subset]
  · simp [W]
  · intro r hr
    exact Finset.mem_Icc.mpr ⟨p.parts_pos (by simpa using hr), Finset.le_sup (f := id) hr⟩

private theorem Ferrers.duplicate (s : Multiset ℕ) (hpos : ∀ r ∈ s, 0 < r) :
    s.card - s.toFinset.card = 1 ↔
      ∃ r : ℕ, 0 < r ∧ s.count r = 2 ∧ ∀ t : ℕ, t ≠ r → s.count t ≤ 1 := by
  have hcount : ∀ r ∈ s.toFinset, 0 < s.count r := by
    intro r hr
    exact Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hr)
  have hone : (∑ _r ∈ s.toFinset, (1 : ℕ)) = s.toFinset.card := by simp
  have hsum : (∑ r ∈ s.toFinset, (s.count r - 1)) + s.toFinset.card = s.card := by
    rw [← Multiset.toFinset_sum_count_eq s, ← hone, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r hr
    have := hcount r hr
    omega
  constructor
  · intro h
    have htotal : (∑ r ∈ s.toFinset, (s.count r - 1)) = 1 := by omega
    have hex : ∃ r ∈ s.toFinset, 0 < s.count r - 1 := by
      by_contra! hn
      have hz : (∑ r ∈ s.toFinset, (s.count r - 1)) = 0 :=
        Finset.sum_eq_zero (fun r hr => by
          have hz := hn r hr
          omega)
      omega
    obtain ⟨r, hr, hp⟩ := hex
    have hle := Finset.single_le_sum (f := fun r => s.count r - 1)
      (fun r _ => Nat.zero_le _) hr
    refine ⟨r, hpos r (by simpa using hr), by omega, ?_⟩
    intro t ht
    by_contra! hgt
    have hts : t ∈ s.toFinset := by
      exact Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (by omega))
    have hbound : ∑ j ∈ ({r, t} : Finset ℕ), (s.count j - 1) ≤
        ∑ j ∈ s.toFinset, (s.count j - 1) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro i hi
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl
        · exact hr
        · exact hts
      · exact fun _ _ _ => Nat.zero_le _
    simp [Ne.symm ht] at hbound
    omega
  · rintro ⟨r, _, hr, hrest⟩
    have hrs : r ∈ s.toFinset := Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (by omega))
    have he : ∑ j ∈ s.toFinset, (s.count j - 1) = 1 := by
      rw [Finset.sum_eq_single_of_mem r hrs]
      · omega
      · intro t _ ht
        have := hrest t ht
        omega
    omega

private theorem Ferrers.gap_double {n : ℕ} (p : Nat.Partition n) :
    ((Finset.Ico 1 (p.parts.toFinset.sup id)).filter (fun r => p.parts.count r = 0)).card = 1 ↔
      ∃ r : ℕ, 0 < r ∧ p.conjugate.parts.count r = 2 ∧
        ∀ t : ℕ, t ≠ r → p.conjugate.parts.count t ≤ 1 := by
  rw [gaps, distinct_count p, ← length_conjugate]
  exact duplicate _ (fun _ h => p.conjugate.parts_pos h)

theorem wishpool_solution : wishpool_target_prop := by
  intro n
  dsimp only
  let e : {p : Nat.Partition n //
      ((Finset.Ico 1 (p.parts.toFinset.sup id)).filter (fun r => p.parts.count r = 0)).card = 1} ≃
      {p : Nat.Partition n // ∃ r : ℕ, 0 < r ∧ p.parts.count r = 2 ∧
        ∀ s : ℕ, s ≠ r → p.parts.count s ≤ 1} := {
    toFun := fun p => ⟨p.val.conjugate, (Ferrers.gap_double p.val).mp p.property⟩
    invFun := fun p => ⟨p.val.conjugate, (Ferrers.gap_double p.val.conjugate).mpr
      (by simpa using p.property)⟩
    left_inv := fun p => Subtype.ext (Nat.Partition.conjugate_conjugate p.val)
    right_inv := fun p => Subtype.ext (Nat.Partition.conjugate_conjugate p.val)
  }
  exact ⟨⟨e, fun _ => rfl, fun _ => rfl⟩⟩
