import U26_Minor
import Q484.Unnumbered.AppASelect

namespace Q484.Tensor
open Q484.Stopping Q484.Unnumbered Submodule Module

private theorem shortXX {κ : Type} [Fintype κ] {n : ℕ}
    (a : Fin n → κ → ℤ) (X : κ → ℤ) (A : ℤ) (ha : A ≠ 0)
    (hx : sepInSpan a (A • X)) :
    integralForm ℂ X ∈ span ℂ (Set.range fun i => integralForm ℂ (a i)) := by
  obtain ⟨d,hd,hm⟩ := hx
  let E := span ℂ (Set.range fun i => integralForm ℂ (a i))
  let L : (κ → ℤ) →ₗ[ℤ] ((κ → ℂ) →ₗ[ℂ] ℂ) :=
    { toFun := integralForm ℂ
      map_add' := by
        intro x y
        apply LinearMap.ext
        intro v
        simp [integralForm_apply,add_mul,Finset.sum_add_distrib]
      map_smul' := by
        intro r x
        apply LinearMap.ext
        intro v
        simp [integralForm_apply, zsmul_eq_mul, Finset.mul_sum, mul_assoc] }
  have sub : span ℤ (Set.range a) ≤ (E.restrictScalars ℤ).comap L := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    change integralForm ℂ (a i) ∈ E
    exact subset_span ⟨i,rfl⟩
  have hh : L (d • (A • X)) ∈ E := sub hm
  rw [map_smul,map_smul,← mul_smul, ← Int.cast_smul_eq_zsmul ℂ] at hh
  have hn : ((d*A : ℤ) : ℂ) ≠ 0 := by exact_mod_cast mul_ne_zero hd ha
  have hmem := E.smul_mem (((d*A : ℤ) : ℂ)⁻¹) hh
  rw [inv_smul_smul₀ hn] at hmem
  change L X ∈ E
  exact hmem

set_option maxHeartbeats 2400000 in
theorem u26_short {κ : Type} [Fintype κ] [DecidableEq κ]
    {N m n B : ℕ} [NeZero N] (b : ℂ)
    (e : Option κ ≃ Fin 3 × Fin 3) (he : e none = (0,0))
    (a : Fin (n+1) → Option κ → ℤ)
    (lin : LinearIndependent ℂ (fun i => integralForm ℂ (a i)))
    (S T : AddSubgroup (Fin 3 × Fin 3 → ZMod N)) [Fintype S]
    (hT : ∀ X, sepInSpan a X → (fun i => (X (e.symm i) : ZMod N)) ∈ T)
    (U : Matrix (Multiplicative (Fin 3 × Fin 3 → ZMod N)) (Multiplicative S × Fin m) ℂ)
    (hU : U * sampleJets (latticePair S)
      (latticeNode (fun i : Fin 3 × Fin 3 => sepZ (2*Real.pi*Complex.I) b i.1 i.2)) m = 1)
    (g : (Fin 3 × Fin 3 → ZMod N) ≃+ (Fin 3 × Fin 3 → ZMod N))
    (M : Matrix (Fin 3) (Fin 3) (ZMod N))
    (hg : ∀ x i j, g x (i,j) = ∑ k, ∑ l, M i k * M j l * x (k,l))
    (hi : 1 < (S.map g.toAddMonoidHom ⊔ T).index)
    (hb : B^(n+1) ≤ (S.map g.toAddMonoidHom ⊔ T).index) (hidx : S.index = m)
    (z H : ℤ) (hH : 0 < H+1) (hm : H+1 ≤ m)
    (ha : ∀ i j, (a i j).natAbs ≤ B)
    (s : Fin (n+1) → ℂ)
    (h : ∀ i, ‖(sepZ (2*Real.pi*Complex.I) z -
      (((z:ℂ)^2 + H*z)/(1+H)) • sepZ (2*Real.pi*Complex.I) 1) (e i).1 (e i).2 -
      ∑ j, s j * (a j i : ℂ)‖ ≤ 1 / 2^m)
    (q : ℚ) (hq : |4*Real.pi^2 - q| < 1 / (q.den : ℝ)^2)
    (hcost : (Fintype.card κ + 1 : ℝ) * (Nat.factorial 9 * (m:ℝ)) *
      ((m:ℝ)^1 / 2^m) < 1 / (2*(q.den : ℝ)))
    (hu : 2 * (↑|(1-z)*(H+1+z)| : ℝ) * (Nat.factorial 9 * (m:ℝ)) < q.den)
    (hz : z ≠ 0) (hz1 : z ≠ 1) (hz2 : z ≠ -H-1) :
    ∃ F : (Option κ → ℤ) →ₗ[ℤ] ℤ,
      (∀ i, F (a i) = 0) ∧
      (∀ Y, (∀ i, |Y i| ≤ 1) → |(F Y : ℝ)| ≤ 40320 * (m:ℝ)^(7/8:ℝ)) ∧
      (∃ t, F (sampleFive e t) ≠ 0) ∧
      z * F (sampleFive e 0) = (H+1+z) * F (sampleFive e 1) ∧
      z * (H * F (sampleFive e 2) + F (sampleFive e 3)) = (H+1+z) * F (sampleFive e 4) := by
  obtain ⟨_,hn,hx,hl,hc⟩ := u26_minor b e he a lin S T hT U hU g M hg hi hb hidx
    z H hH hm ha s h q hq hcost hu
  have hxx := shortXX a _ _ (mul_ne_zero (sub_ne_zero.mpr (Ne.symm hz1))
    (show H+1+z ≠ 0 by omega)) hx
  let Z := sepZ (2*Real.pi*Complex.I) b
  have hs : Z.transpose = Z := by
    apply Matrix.ext
    intro i j
    exact mul_comm _ _
  have ho := six_outside_span e he a S T hT Z hs (sepConditioned_of_sampleJets S Z U hU) g M hg hi
  have price := sepSixPrice S g T hidx hb
  obtain ⟨t,ht⟩ := ho.resolve_left (not_not.mpr hxx)
  let r : (Option κ → ℤ) →ₗ[ℤ] (κ → ℤ) :=
    { toFun := fun x j => x (some j)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let v := fun i => integralForm ℂ (r (a i))
  have dep : ¬ LinearIndependent ℂ v := by
    intro hind
    obtain ⟨c,heq⟩ := (mem_span_range_iff_exists_fun ℂ).mp hxx
    have hj (j : κ) : ∑ i, c i * (a i (some j) : ℂ) = 0 := by
      simpa [LinearMap.sum_apply,integralForm_apply,Pi.single_apply] using
        LinearMap.congr_fun heq (Pi.single (some j) 1)
    have zero : ∀ i, c i = 0 := by
      apply Fintype.linearIndependent_iff.mp hind c
      apply LinearMap.ext
      intro x
      change (∑ i, c i • integralForm ℂ (fun j => a i (some j))) x = 0
      simp only [LinearMap.sum_apply,LinearMap.smul_apply,integralForm_apply,
        smul_eq_mul,Finset.mul_sum,← mul_assoc]
      rw [Finset.sum_comm]
      simp [← Finset.sum_mul,hj]
    have bad := LinearMap.congr_fun heq (Pi.single none 1)
    simp [zero,integralForm_apply,Pi.single_apply] at bad
  let k := finrank ℂ (span ℂ (Set.range v))
  have hk : k ≤ n := by
    have hle : k ≤ Fintype.card (Fin (n+1)) := finrank_range_le_card (R := ℂ) v
    have hne : Fintype.card (Fin (n+1)) ≠ k :=
      fun eq => dep (linearIndependent_iff_card_eq_finrank_span.mpr eq)
    rw [Fintype.card_fin] at hle hne
    omega
  obtain ⟨f,hf,hspan,hind⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ (Set.range v)
  choose u hu' using hf
  let rows : Fin k → κ → ℤ := fun i => r (a (u i))
  have eq : (fun i => integralForm ℂ (rows i)) = f := funext hu'
  have li : LinearIndependent ℂ (fun i => integralForm ℂ (rows i)) := by rw [eq]; exact hind
  have ext := sepOutside a _ ht hxx u li
  obtain ⟨G,hG,hrows,hsize⟩ := sep_minor_form rows (r (sampleFive e t)) ext B
    (fun i j => ha (u i) (some j))
  let F := G.comp r
  have van {ι : Type} (w : ι → Option κ → ℤ) (hw : ∀ i, F (w i) = 0)
      (Y : Option κ → ℤ) (hy : ∃ d : ℤ, d ≠ 0 ∧ d • Y ∈ span ℤ (Set.range w)) :
      F Y = 0 := by
    obtain ⟨d,hd,hdY⟩ := hy
    have sub : span ℤ (Set.range w) ≤ LinearMap.ker F := by
      apply span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact hw i
    have hdy : F (d • Y) = 0 := sub hdY
    rw [map_smul,smul_eq_mul] at hdy
    exact (mul_eq_zero.mp hdy).resolve_left hd
  have kill (i) : F (a i) = 0 := by
    have hmem : integralForm ℂ (r (a i)) ∈ span ℂ (Set.range fun j => integralForm ℂ (rows j)) := by
      rw [eq,hspan]
      exact subset_span ⟨i,rfl⟩
    obtain ⟨d,hd,hdy⟩ := sepIntegralSpan rows _ hmem
    have sub : span ℤ (Set.range rows) ≤ LinearMap.ker G := by
      apply span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact hrows j
    have hh : G (d • r (a i)) = 0 := sub hdy
    rw [map_smul,smul_eq_mul] at hh
    exact (mul_eq_zero.mp hh).resolve_left hd
  have e1 := van a kill _ hl
  have e2 := van a kill _ hc
  simp only [map_add,map_smul,smul_eq_mul] at e1 e2
  refine ⟨F,kill,?_,⟨t,hG⟩,?_,?_⟩
  · intro Y hY
    have hbound : |(F Y : ℝ)| ≤ (((k+1)*k.factorial*B^k : ℕ) : ℝ) := by
      rw [← Int.cast_abs]
      exact_mod_cast (show |F Y| ≤ (((k+1)*k.factorial*B^k : ℕ) : ℤ) from
        hsize (r Y) (fun j => hY (some j)))
    have hm1 : (1:ℝ) ≤ m := by exact_mod_cast (show (1:ℕ) ≤ m by omega)
    have hp : (0:ℝ) < m := zero_lt_one.trans_le hm1
    have fac : (((k+1)*k.factorial : ℕ) : ℝ) ≤ 40320 := by
      exact_mod_cast (show (k+1)*k.factorial ≤ 40320 by
        rw [← Nat.factorial_succ]
        exact (Nat.factorial_le (show k+1 ≤ 8 by omega)).trans (by decide))
    rw [Nat.cast_mul,Nat.cast_pow] at hbound
    refine hbound.trans (mul_le_mul fac ?_ (by positivity) (by positivity))
    by_cases hb0 : B = 0
    · subst B
      exact (pow_le_one₀ (by positivity : (0:ℝ) ≤ (↑(0:ℕ) : ℝ)) (by norm_num) (n := k)).trans
        (Real.one_le_rpow hm1 (by norm_num))
    have hb1 : (1:ℝ) ≤ B := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hb0
    apply le_of_pow_le_pow_left₀ (n := 8) (by norm_num) (Real.rpow_pos_of_pos hp (7/8:ℝ)).le
    rw [← Real.rpow_mul_natCast hp.le, show (7/8:ℝ) * (↑(8:ℕ):ℝ) = (↑(7:ℕ):ℝ) by norm_num,
      Real.rpow_natCast, ← pow_mul]
    exact (pow_le_pow_right₀ hb1 (show k*8 ≤ (n+1)*7 by omega)).trans
      (by rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) price 7)
  · apply mul_left_cancel₀ (sub_ne_zero.mpr hz1)
    linear_combination e1
  · apply mul_left_cancel₀ (sub_ne_zero.mpr hz1)
    linear_combination e2

#print axioms u26_short
end Q484.Tensor
