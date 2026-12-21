import JPackStoppedFinite
namespace Q484.CrystalFull
open Q484.Height Q484.JointCrystal Q484.Crystal MvPolynomial
attribute [local instance] primeFact
noncomputable section
variable {σ : Type} [DecidableEq σ] [Fintype σ]
  {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
  {E : Option σ → WeierstrassCurve.Affine K} (d : ∀ i, CurveBetti (E i) L)


private theorem primeProductLarge (S : Finset ℕ) (hp : ∀ r ∈ S, Nat.Prime r) :
    (4 : ℕ) ^ S.card < 4 * (∏ r ∈ S, r) := by
  have large (T : Finset ℕ) (ht : T ⊆ S) (h2 : 2 ∉ T) (h3 : 3 ∉ T) :
      4 ^ T.card ≤ ∏ r ∈ T, r := by
    calc
      _ = ∏ _r ∈ T, (4 : ℕ) := by simp
      _ ≤ ∏ r ∈ T, r := by
        apply Finset.prod_le_prod
        intro r hr
        have := (hp r (ht hr)).two_le
        have hne2 : r ≠ 2 := fun he => h2 (he ▸ hr)
        have hne3 : r ≠ 3 := fun he => h3 (he ▸ hr)
        omega
  have odd (T : Finset ℕ) (ht : T ⊆ S) (h2 : 2 ∉ T) :
      4 ^ T.card < 2 * (∏ r ∈ T, r) := by
    by_cases h3 : 3 ∈ T
    · have h := large (T.erase 3) ((Finset.erase_subset 3 T).trans ht)
        (fun hm => h2 (Finset.mem_of_mem_erase hm)) (Finset.notMem_erase _ _)
      have hpos : 0 < (4 : ℕ) ^ (T.erase 3).card := by positivity
      rw [← Finset.card_erase_add_one h3, pow_succ,
        ← Finset.mul_prod_erase T (fun r => r) h3]
      omega
    · have h := large T ht h2 h3
      have hpos : 0 < (4 : ℕ) ^ T.card := by positivity
      omega
  by_cases h2 : 2 ∈ S
  · have h := odd (S.erase 2) (Finset.erase_subset 2 S) (Finset.notMem_erase _ _)
    rw [← Finset.card_erase_add_one h2, pow_succ,
      ← Finset.mul_prod_erase S (fun r => r) h2]
    omega
  · have h := odd S (fun _ hx => hx) h2
    omega

private theorem primeProductDvd (S : Finset ℕ) (hp : ∀ r ∈ S, Nat.Prime r)
    (n : ℕ) (hd : ∀ r ∈ S, r ∣ n) : (∏ r ∈ S, r) ∣ n := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert r S hr ih =>
    rw [Finset.prod_insert hr]
    have hpr := hp r (Finset.mem_insert_self _ _)
    have hps : ∀ q ∈ S, Nat.Prime q := fun q hq => hp q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime r (∏ q ∈ S, q) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      exact (Nat.coprime_primes hpr (hps q hq)).mpr (fun he => hr (he.symm ▸ hq))
    exact hcop.mul_dvd_of_dvd_of_dvd (hd r (Finset.mem_insert_self _ _))
      (ih hps (fun q hq => hd q (Finset.mem_insert_of_mem hq)))

theorem finite_of_reduced_equations
    {h : ℕ} (R : Form σ h) (z : σ → Fin 5 → ℤ)
    {J D : Type} (F : Frame ℂ) (hF : F.det ≠ 0)
    (v : J → Words σ h → ℤ) (a : D → Words σ h → ℤ)
    (initial : pairColumn h F (fun _ : σ => F) ∈
      Submodule.span ℂ (Set.range (fun j i => (v j i : ℂ))))
    (kill : ∀ j, R (fun i => (v j i : ℂ)) = 0)
    (eqs : ∀ y, y ∈ Submodule.span ℂ (Set.range (fun j i => (v j i : ℂ))) ↔
      ∀ t, ∑ i, (a t i : ℂ) * y i = 0)
    (S : Finset ℕ) (prime : ∀ r ∈ S, Nat.Prime r)
    (good : ∀ r, ∀ hr : r ∈ S, GoodPlace d ⟨r,prime r hr⟩)
    (reduced : ∀ r ∈ S, ∀ y : Words σ h → ZMod r,
      y ∈ Submodule.span (ZMod r) (Set.range (fun j i => (v j i : ZMod r))) ↔
      ∀ t, ∑ i, (a t i : ZMod r) * y i = 0)
    (ann : ∀ r, ∀ hr : r ∈ S, ∀ (g : L ≃ₐ[K] L) (j : J) (t : D),
      ∑ i, (a t i : ZMod r) * tateTensor d ⟨r,prime r hr⟩ g
        (fun l => (v j l : ZMod r)) i = 0)
    (m u b e : ℕ) (card : Fintype.card (Words σ h) ≤ 2^m)
    (ha : ∀ t i, |a t i| ≤ 2^u) (hv : ∀ j l, |v j l| ≤ 2^b)
    (entry : ∀ (s : σ) (i l : Letter σ),
      |wholeBlock (oneFactor s (intWord (z s))) i l| ≤ 2^e)
    (size : 2*m + u + b + e*h < S.card)
    {p : MvPolynomial (Empty ⊕ Slots σ) ℚ}
    (read : ∀ (U : Frame ℂ) (V : σ → Frame ℂ), U.det ≠ 0 →
      R (pairColumn h U V) =
        U.det ^ h * aeval (manyEntries Empty.elim (fun i => U⁻¹ * V i)) p) :
    Nonempty (ManyFiniteData σ p z) := by
  have stable : ∀ r, ∀ hr : r ∈ S, ∀ (g : L ≃ₐ[K] L) (j : J),
      tateTensor d ⟨r,prime r hr⟩ g (fun i => (v j i : ZMod r)) ∈
        Submodule.span (ZMod r) (Set.range (fun j i => (v j i : ZMod r))) :=
    fun r hr g j => (reduced r hr _).mpr (ann r hr g j)
  refine ⟨finite_of_lattice d read ⟨J,D,F,hF,v,a,initial,kill,eqs,S,prime,good,stable,?_⟩⟩
  intro s t j
  let M := wordBlock (R := ℤ) (h := h) (oneFactor s (intWord (z s)))
  let x := ∑ i, a t i * (∑ l, M i l * v j l)
  change |x| < (2 : ℤ)^S.card
  have hd : (∏ r ∈ S, r) ∣ x.natAbs := by
    apply primeProductDvd S prime
    intro r hr
    obtain ⟨c,hc⟩ := stable_word d v ⟨r,prime r hr⟩ (good r hr) (stable r hr) s (z s) j
    have hz : (x : ZMod r) = 0 := by
      let y : Words σ h → ZMod r := fun i => ∑ l, (M i l : ZMod r) * (v j l : ZMod r)
      have hy : y ∈ Submodule.span (ZMod r) (Set.range (fun j i => (v j i : ZMod r))) := by
        rw [← Finsupp.range_linearCombination]
        refine ⟨c,?_⟩
        funext i
        simpa only [Finsupp.linearCombination_apply,Finsupp.sum,Finset.sum_apply,
          Pi.smul_apply,smul_eq_mul] using (hc i).symm
      simpa only [x,y,Int.cast_sum,Int.cast_mul] using (reduced r hr y).mp hy t
    simpa using Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz)
  have hM (i l : Words σ h) : |M i l| ≤ (2 : ℤ)^(e*(2*h)) := by
    unfold M wordBlock
    rw [Finset.abs_prod]
    calc
      _ ≤ ∏ _t : Fin (2*h), (2 : ℤ)^e :=
        Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun t _ => entry s (i t) (l t))
      _ = (2 : ℤ)^(e*(2*h)) := by
        rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,pow_mul (2 : ℤ) e (2*h)]
  have hx : |x| ≤ (2 : ℤ)^(2*m+u+b+e*(2*h)) := by
    have hA : 0 ≤ (2 : ℤ)^u := by positivity
    have hC : 0 ≤ (2 : ℤ)^(e*(2*h)) := by positivity
    have inner (i : Words σ h) :
        |∑ l, M i l * v j l| ≤ (Fintype.card (Words σ h) : ℤ) * (((2 : ℤ)^(e*(2*h))) * ((2 : ℤ)^b)) := by
      calc
        _ ≤ ∑ l, |M i l * v j l| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _l : Words σ h, ((2 : ℤ)^(e*(2*h))) * ((2 : ℤ)^b) := by
          apply Finset.sum_le_sum
          intro l _
          rw [abs_mul]
          exact mul_le_mul (hM i l) (hv j l) (abs_nonneg _) hC
        _ = _ := by simp [nsmul_eq_mul]
    unfold x
    calc
      _ ≤ ∑ i, |a t i * ∑ l, M i l * v j l| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Words σ h, ((2 : ℤ)^u) * ((Fintype.card (Words σ h) : ℤ) * (((2 : ℤ)^(e*(2*h))) * ((2 : ℤ)^b))) := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul]
        exact mul_le_mul (ha t i) (inner i) (abs_nonneg _) hA
      _ = (Fintype.card (Words σ h) : ℤ)^2 * ((2 : ℤ)^u) * ((2 : ℤ)^b) * ((2 : ℤ)^(e*(2*h))) := by simp [nsmul_eq_mul]; ring
      _ ≤ ((2 : ℤ)^m)^2 * 2^u * 2^b * 2^(e*(2*h)) := by
        have hc : (Fintype.card (Words σ h) : ℤ) ≤ (2 : ℤ)^m := by exact_mod_cast card
        gcongr
      _ = (2 : ℤ)^(2*m+u+b+e*(2*h)) := by
        rw [← pow_mul,Nat.mul_comm m 2,← pow_add,← pow_add,← pow_add]
  have hzero : x = 0 := by
    by_contra hn
    have hlo := Nat.le_of_dvd (Int.natAbs_pos.mpr hn) hd
    rw [← Int.natCast_natAbs] at hx
    have hnat : x.natAbs ≤ 2^(2*m+u+b+e*(2*h)) := by exact_mod_cast hx
    have hp := primeProductLarge S prime
    have hexp : 2 + (2*m+u+b+e*(2*h)) ≤ 2*S.card := by
      rw [← Nat.mul_assoc e 2 h, Nat.mul_comm e 2, Nat.mul_assoc 2 e h]
      omega
    have hpow : 4 * (2:ℕ)^(2*m+u+b+e*(2*h)) ≤ 4^S.card := by
      calc
        _ = (2:ℕ)^(2+(2*m+u+b+e*(2*h))) := by
          exact (pow_add (2 : ℕ) 2 (2*m+u+b+e*(2*h))).symm
        _ ≤ (2:ℕ)^(2*S.card) := Nat.pow_le_pow_right (by decide) hexp
        _ = 4^S.card := by rw [pow_mul]; norm_num
    omega
  rw [hzero, abs_zero]
  positivity
end
end Q484.CrystalFull
