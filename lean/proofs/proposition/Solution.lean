import Target

private def krawtchoukP (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i m => (Nat.choose m.val i.val : ℤ)

private def krawtchoukU (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  fun m j => (-1 : ℤ) ^ (j.val - m.val) * (2 : ℤ) ^ m.val * (Nat.choose j.val m.val : ℤ)

private def krawtchoukQ (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  (krawtchoukU n).submatrix Fin.rev id

private def krawtchoukLHS (a j i : ℕ) : ℤ :=
  ∑ r ∈ Finset.range (j + 1),
    (-1 : ℤ) ^ r * (2 : ℤ) ^ (j - r) * (Nat.choose j r : ℤ) * (Nat.choose (a + r) i : ℤ)

private def krawtchoukRHS (a j i : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (i + 1),
    (-1 : ℤ) ^ k * (Nat.choose j k : ℤ) * (Nat.choose a (i - k) : ℤ)

private theorem krawtchoukLHS_step (a j i : ℕ) :
    krawtchoukLHS a (j + 1) i = 2 * krawtchoukLHS a j i - krawtchoukLHS (a + 1) j i := by
  unfold krawtchoukLHS
  rw [Finset.sum_range_succ']
  have h0 : (-1 : ℤ) ^ 0 * (2 : ℤ) ^ (j + 1 - 0) * (Nat.choose (j + 1) 0 : ℤ) *
      (Nat.choose (a + 0) i : ℤ) =
      2 * ((-1 : ℤ) ^ 0 * (2 : ℤ) ^ (j - 0) * (Nat.choose j 0 : ℤ) *
        (Nat.choose (a + 0) i : ℤ)) := by
    simp [pow_succ]
    ring
  have hsplit : ∀ r ∈ Finset.range (j + 1),
      (-1 : ℤ) ^ (r + 1) * (2 : ℤ) ^ (j + 1 - (r + 1)) * (Nat.choose (j + 1) (r + 1) : ℤ) *
        (Nat.choose (a + (r + 1)) i : ℤ) =
      2 * ((-1 : ℤ) ^ (r + 1) * (2 : ℤ) ^ (j - (r + 1)) * (Nat.choose j (r + 1) : ℤ) *
        (Nat.choose (a + (r + 1)) i : ℤ)) -
      (-1 : ℤ) ^ r * (2 : ℤ) ^ (j - r) * (Nat.choose j r : ℤ) *
        (Nat.choose (a + 1 + r) i : ℤ) := by
    intro r hr
    rw [Finset.mem_range] at hr
    rw [Nat.choose_succ_succ, Nat.cast_add]
    have h1 : a + (r + 1) = a + 1 + r := by omega
    rw [h1]
    by_cases hlt : r + 1 ≤ j
    · have hpow : (2 : ℤ) ^ (j - r) = 2 * (2 : ℤ) ^ (j - (r + 1)) := by
        have heq : j - r = (j - (r + 1)) + 1 := by omega
        rw [heq, pow_succ]
        ring
      have hsub : j + 1 - (r + 1) = j - r := by omega
      rw [hsub, hpow, pow_succ]
      ring
    · have hgt : j < r + 1 := by omega
      rw [Nat.choose_eq_zero_of_lt hgt]
      have hsub : j + 1 - (r + 1) = j - r := by omega
      rw [hsub, pow_succ]
      simp
  rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum, h0]
  have hsum2 : ∑ x ∈ Finset.range (j + 1),
      (-1 : ℤ) ^ (x + 1) * (2 : ℤ) ^ (j - (x + 1)) * (Nat.choose j (x + 1) : ℤ) *
        (Nat.choose (a + (x + 1)) i : ℤ) +
      (-1 : ℤ) ^ 0 * (2 : ℤ) ^ (j - 0) * (Nat.choose j 0 : ℤ) * (Nat.choose (a + 0) i : ℤ) =
      ∑ r ∈ Finset.range (j + 1),
        (-1 : ℤ) ^ r * (2 : ℤ) ^ (j - r) * (Nat.choose j r : ℤ) * (Nat.choose (a + r) i : ℤ) := by
    rw [← Finset.sum_range_succ' (fun r => (-1 : ℤ) ^ r * (2 : ℤ) ^ (j - r) *
      (Nat.choose j r : ℤ) * (Nat.choose (a + r) i : ℤ)) (j + 1)]
    rw [Finset.sum_range_succ]
    simp
  linarith

private theorem krawtchoukRHS_step_a (a j i : ℕ) :
    krawtchoukRHS (a + 1) j (i + 1) = krawtchoukRHS a j (i + 1) + krawtchoukRHS a j i := by
  unfold krawtchoukRHS
  rw [Finset.sum_range_succ (fun k => (-1 : ℤ) ^ k * (Nat.choose j k : ℤ) *
    (Nat.choose (a + 1) (i + 1 - k) : ℤ)) (i + 1)]
  rw [Finset.sum_range_succ (fun k => (-1 : ℤ) ^ k * (Nat.choose j k : ℤ) *
    (Nat.choose a (i + 1 - k) : ℤ)) (i + 1)]
  have hterm : ∀ k ∈ Finset.range (i + 1),
      (-1 : ℤ) ^ k * (Nat.choose j k : ℤ) * (Nat.choose (a + 1) (i + 1 - k) : ℤ) =
      (-1 : ℤ) ^ k * (Nat.choose j k : ℤ) * (Nat.choose a (i + 1 - k) : ℤ) +
      (-1 : ℤ) ^ k * (Nat.choose j k : ℤ) * (Nat.choose a (i - k) : ℤ) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have heq : i + 1 - k = (i - k) + 1 := by omega
    rw [heq, Nat.choose_succ_succ, Nat.cast_add]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  simp
  ring

private theorem krawtchoukRHS_step_j (a j i : ℕ) :
    krawtchoukRHS a (j + 1) (i + 1) = krawtchoukRHS a j (i + 1) - krawtchoukRHS a j i := by
  unfold krawtchoukRHS
  rw [Finset.sum_range_succ' (fun k => (-1 : ℤ) ^ k * (Nat.choose (j + 1) k : ℤ) *
    (Nat.choose a (i + 1 - k) : ℤ)) (i + 1)]
  rw [Finset.sum_range_succ' (fun k => (-1 : ℤ) ^ k * (Nat.choose j k : ℤ) *
    (Nat.choose a (i + 1 - k) : ℤ)) (i + 1)]
  have hterm : ∀ k ∈ Finset.range (i + 1),
      (-1 : ℤ) ^ (k + 1) * (Nat.choose (j + 1) (k + 1) : ℤ) * (Nat.choose a (i + 1 - (k + 1)) : ℤ) =
      (-1 : ℤ) ^ (k + 1) * (Nat.choose j (k + 1) : ℤ) * (Nat.choose a (i + 1 - (k + 1)) : ℤ) -
      (-1 : ℤ) ^ k * (Nat.choose j k : ℤ) * (Nat.choose a (i - k) : ℤ) := by
    intro k _
    rw [Nat.choose_succ_succ, Nat.cast_add, Nat.succ_sub_succ_eq_sub, pow_succ]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
  simp
  ring

private theorem krawtchoukLHS_eq_RHS (j : ℕ) :
    ∀ a i : ℕ, krawtchoukLHS a j i = krawtchoukRHS a j i := by
  induction j with
  | zero =>
    intro a i
    unfold krawtchoukLHS krawtchoukRHS
    rw [Finset.sum_range_one, Finset.sum_range_succ']
    have hzero : ∀ k ∈ Finset.range i,
        (-1 : ℤ) ^ (k + 1) * (Nat.choose 0 (k + 1) : ℤ) * (Nat.choose a (i - (k + 1)) : ℤ) = 0 := by
      intro k _
      simp
    rw [Finset.sum_eq_zero hzero]
    simp
  | succ j ih =>
    intro a i
    rw [krawtchoukLHS_step, ih a i, ih (a + 1) i]
    cases i with
    | zero =>
      unfold krawtchoukRHS
      simp
    | succ i =>
      rw [krawtchoukRHS_step_a, krawtchoukRHS_step_j]
      ring

private theorem krawtchoukRHS_eq_min (a j i : ℕ) :
    krawtchoukRHS a j i =
      ∑ k ∈ Finset.range (min i j + 1),
        (-1 : ℤ) ^ k * (Nat.choose j k : ℤ) * (Nat.choose a (i - k) : ℤ) := by
  unfold krawtchoukRHS
  by_cases h : i ≤ j
  · rw [Nat.min_eq_left h]
  · rw [Nat.min_eq_right (Nat.le_of_not_le h)]
    symm
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro k hk hnot
    rw [Finset.mem_range] at hk hnot
    have hgt : j < k := by omega
    simp [Nat.choose_eq_zero_of_lt hgt]

private theorem speziaMatrix_eq_mul (n : ℕ) :
    speziaMatrix n = krawtchoukP n * krawtchoukQ n := by
  ext i j
  simp only [Matrix.mul_apply, krawtchoukP, krawtchoukQ, Matrix.submatrix_apply, id_eq, krawtchoukU]
  have hrev : ∑ m : Fin n,
      (Nat.choose m.val i.val : ℤ) *
        ((-1 : ℤ) ^ (j.val - m.rev.val) * (2 : ℤ) ^ m.rev.val * (Nat.choose j.val m.rev.val : ℤ)) =
      ∑ s : Fin n,
        (Nat.choose (n - 1 - s.val) i.val : ℤ) *
          ((-1 : ℤ) ^ (j.val - s.val) * (2 : ℤ) ^ s.val * (Nat.choose j.val s.val : ℤ)) := by
    refine Fintype.sum_equiv Fin.revPerm _ _ ?_
    intro m
    have h1 : n - 1 - (Fin.revPerm m).val = m.val := by
      simp [Fin.revPerm, Fin.val_rev]
      omega
    rw [h1]
    rfl
  rw [hrev, Fin.sum_univ_eq_sum_range (fun s =>
    (Nat.choose (n - 1 - s) i.val : ℤ) *
      ((-1 : ℤ) ^ (j.val - s) * (2 : ℤ) ^ s * (Nat.choose j.val s : ℤ))) n]
  have htrunc : ∑ s ∈ Finset.range n,
      (Nat.choose (n - 1 - s) i.val : ℤ) *
        ((-1 : ℤ) ^ (j.val - s) * (2 : ℤ) ^ s * (Nat.choose j.val s : ℤ)) =
      ∑ s ∈ Finset.range (j.val + 1),
        (Nat.choose (n - 1 - s) i.val : ℤ) *
          ((-1 : ℤ) ^ (j.val - s) * (2 : ℤ) ^ s * (Nat.choose j.val s : ℤ)) := by
    symm
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro s hs hnot
    rw [Finset.mem_range] at hs hnot
    have hgt : j.val < s := by omega
    simp [Nat.choose_eq_zero_of_lt hgt]
  rw [htrunc]
  have hflip : ∑ s ∈ Finset.range (j.val + 1),
      (Nat.choose (n - 1 - s) i.val : ℤ) *
        ((-1 : ℤ) ^ (j.val - s) * (2 : ℤ) ^ s * (Nat.choose j.val s : ℤ)) =
      krawtchoukLHS (n - 1 - j.val) j.val i.val := by
    unfold krawtchoukLHS
    rw [← Finset.sum_range_reflect (fun r =>
      (-1 : ℤ) ^ r * (2 : ℤ) ^ (j.val - r) * (Nat.choose j.val r : ℤ) *
        (Nat.choose (n - 1 - j.val + r) i.val : ℤ)) (j.val + 1)]
    apply Finset.sum_congr rfl
    intro s hs
    rw [Finset.mem_range] at hs
    have h1 : j.val + 1 - 1 - s = j.val - s := by omega
    have h2 : j.val - (j.val - s) = s := by omega
    have h3 : n - 1 - j.val + (j.val - s) = n - 1 - s := by omega
    rw [h1, h2, h3, Nat.choose_symm (by omega)]
    ring
  rw [hflip, krawtchoukLHS_eq_RHS, krawtchoukRHS_eq_min]
  rfl

private theorem det_of_upper_tri {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (h : ∀ i j : Fin n, j < i → A i j = 0) :
    A.det = ∏ i : Fin n, A i i := by
  rw [Matrix.det_apply]
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
  · simp
  · intro σ _ hσ
    have hex : ∃ i : Fin n, i < σ i := by
      by_contra hall
      push Not at hall
      have hsum : ∑ i : Fin n, (σ i).val = ∑ i : Fin n, i.val :=
        Fintype.sum_equiv σ _ _ (fun _ => rfl)
      have heq : ∀ i ∈ (Finset.univ : Finset (Fin n)), (σ i).val = i.val :=
        (Finset.sum_eq_sum_iff_of_le (fun i _ => Fin.le_def.mp (hall i))).mp hsum
      exact hσ (Equiv.ext fun i => Fin.ext (heq i (Finset.mem_univ i)))
    rcases hex with ⟨i, hi⟩
    have hprod : ∏ j : Fin n, A (σ j) j = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (h (σ i) i hi)
    simp [hprod]
  · intro h1
    exact absurd (Finset.mem_univ _) h1

private theorem krawtchoukP_det (n : ℕ) : (krawtchoukP n).det = 1 := by
  rw [det_of_upper_tri]
  · apply Finset.prod_eq_one
    intro i _
    simp [krawtchoukP]
  · intro i m him
    exact Nat.cast_eq_zero.mpr (Nat.choose_eq_zero_of_lt him)

private theorem krawtchoukU_det (n : ℕ) :
    (krawtchoukU n).det = (2 : ℤ) ^ (n * (n - 1) / 2) := by
  rw [det_of_upper_tri]
  · have hdiag : ∀ i ∈ (Finset.univ : Finset (Fin n)), krawtchoukU n i i = (2 : ℤ) ^ i.val := by
      intro i _
      simp [krawtchoukU]
    rw [Finset.prod_congr rfl hdiag, Finset.prod_pow_eq_pow_sum]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun k => k) n, Finset.sum_range_id]
  · intro m j hmj
    simp [krawtchoukU, Nat.choose_eq_zero_of_lt hmj]

private theorem sign_revPerm_eq (n : ℕ) :
    (Equiv.Perm.sign (Fin.revPerm (n := n)) : ℤ) = (-1 : ℤ) ^ (n * (n - 1) / 2) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 =>
      have h1 : Fin.revPerm (n := 0) = 1 := Subsingleton.elim _ _
      rw [h1]; simp
    | 1 =>
      have h1 : Fin.revPerm (n := 1) = 1 := Subsingleton.elim _ _
      rw [h1]; simp
    | n + 2 =>
      let f : Fin n → Fin (n + 2) := fun i => ⟨i.val + 1, by omega⟩
      have hf : Function.Injective f := fun a b h => Fin.ext (by
        have := congrArg Fin.val h; simp [f] at this; exact this)
      let inner : Equiv.Perm (Fin (n + 2)) := Equiv.Perm.extendDomain (Fin.revPerm (n := n))
        (Equiv.ofInjective f hf)
      have hdecomp : Fin.revPerm (n := n + 2) =
          Equiv.swap (0 : Fin (n + 2)) ⟨n + 1, by omega⟩ * inner := by
        apply Equiv.ext
        intro x
        simp only [Equiv.Perm.mul_apply, Fin.revPerm_apply]
        by_cases hx0 : x.val = 0
        · have hx : x = 0 := Fin.ext hx0
          rw [hx]
          have hnot : (0 : Fin (n + 2)) ∉ Set.range f := by
            rintro ⟨i, hi⟩
            have := congrArg Fin.val hi
            simp [f] at this
          rw [Equiv.Perm.extendDomain_apply_not_subtype _ _ hnot, Equiv.swap_apply_left]
          apply Fin.ext; simp
        · by_cases hxn : x.val = n + 1
          · have hx : x = ⟨n + 1, by omega⟩ := Fin.ext hxn
            rw [hx]
            have hnot : (⟨n + 1, by omega⟩ : Fin (n + 2)) ∉ Set.range f := by
              rintro ⟨i, hi⟩
              have := congrArg Fin.val hi
              simp [f] at this
              omega
            rw [Equiv.Perm.extendDomain_apply_not_subtype _ _ hnot, Equiv.swap_apply_right]
            apply Fin.ext; simp [Fin.val_rev]
          · let y : Fin n := ⟨x.val - 1, by omega⟩
            have hxy : x = f y := Fin.ext (by simp [f, y]; omega)
            rw [hxy]
            have happ : inner (f y) = f (Fin.revPerm y) := by
              simpa [inner] using Equiv.Perm.extendDomain_apply_image (Fin.revPerm (n := n))
                (Equiv.ofInjective f hf) y
            rw [happ]
            have hne0 : f (Fin.revPerm y) ≠ (0 : Fin (n + 2)) := by
              intro h; have := congrArg Fin.val h; simp [f] at this
            have hnen : f (Fin.revPerm y) ≠ ⟨n + 1, by omega⟩ := by
              intro h; have := congrArg Fin.val h; simp [f] at this; omega
            rw [Equiv.swap_apply_of_ne_of_ne hne0 hnen]
            apply Fin.ext
            simp [f, y, Fin.val_rev]
            omega
      rw [hdecomp, map_mul, Units.val_mul]
      have hne : (0 : Fin (n + 2)) ≠ ⟨n + 1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; simp at this
      rw [Equiv.Perm.sign_swap hne]
      have hinner : Equiv.Perm.sign inner = Equiv.Perm.sign (Fin.revPerm (n := n)) :=
        Equiv.Perm.sign_extendDomain _ _
      rw [hinner, ih n (by omega)]
      have hpar : (n + 2) * (n + 2 - 1) / 2 = n * (n - 1) / 2 + (2 * n + 1) := by
        cases n with
        | zero => decide
        | succ m =>
          change (m + 3) * (m + 2) / 2 = (m + 1) * m / 2 + (2 * (m + 1) + 1)
          have h1 : (m + 3) * (m + 2) = (m + 1) * m + (2 * (m + 1) + 1) * 2 := by ring
          rw [h1, Nat.add_mul_div_right _ _ (by decide : 0 < 2)]
      rw [hpar, pow_add, pow_add, pow_one, pow_mul]
      norm_num

theorem wishpool_solution : wishpool_target_prop := by
  intro n
  rw [speziaMatrix_eq_mul, Matrix.det_mul, krawtchoukP_det, one_mul]
  have hQ : krawtchoukQ n = (krawtchoukU n).submatrix Fin.revPerm id := by
    ext i j
    rfl
  rw [hQ, Matrix.det_permute, sign_revPerm_eq, krawtchoukU_det]
  change (-1 : ℤ) ^ (n * (n - 1) / 2) * (2 : ℤ) ^ (n * (n - 1) / 2) = (-2 : ℤ) ^ (n * (n - 1) / 2)
  rw [← mul_pow]
  norm_num
