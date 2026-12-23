import U26

namespace Q484.Tensor.U27Large
open Q484.Stopping Q484.Unnumbered Filter
set_option maxHeartbeats 4500000

/-- Only the recomputed index pays for the columns. The larger subgroup
used for the character obstruction is kept separate. -/
theorem recomputed_le {G : Type} [AddCommGroup G] [Finite G] {m : ℕ}
    (S : AddSubgroup G) (g : G ≃+ G) (T : AddSubgroup G) (hm : S.index = m) :
    (S.map g.toAddMonoidHom ⊔ T).index ≤ m := by
  have hd : (S.map g.toAddMonoidHom ⊔ T).index ∣ (S.map g.toAddMonoidHom).index :=
    AddSubgroup.index_dvd_of_le le_sup_left
  have he : (S.map g.toAddMonoidHom).index = S.index := S.index_map_equiv g
  rw [he] at hd
  exact (Nat.le_of_dvd (Nat.pos_of_ne_zero S.index_ne_zero_of_finite) hd).trans hm.le

theorem margin_eventually {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) :
    ∀ᶠ k in atTop, ∀ B e D : ℕ, r k * (B : ℝ)^e ≤ D → B^e ≤ D := by
  filter_upwards [hr.eventually (eventually_ge_atTop 1)] with k hk
  intro B e D h
  have hle : (B : ℝ)^e ≤ D :=
    (le_mul_of_one_le_left (by positivity) hk).trans h
  exact_mod_cast hle

section
open Real
private theorem u27_coeff {κ : Type} [Fintype κ] [DecidableEq κ] {m δ : ℝ} {z H : ℤ}
    (p : SepFull κ m z H δ) (q : ℚ)
    (hq : |4*Real.pi^2 - q| < 1 / (q.den : ℝ)^2) (hδ : 0 ≤ δ)
    (hcost : (Fintype.card κ + 1 : ℝ) * (Nat.factorial 9 * m) * δ < 1 / (2*(q.den : ℝ)))
    (hu : 2 * (↑|(1-z)*(H+1+z)| : ℝ) * (Nat.factorial 9 * m : ℝ) < q.den)
    :
    let A := (1-z)*(H+1+z)
    let B := z*(z-1)
    sepInSpan p.a (A • (Pi.single none 1 : Option κ → ℤ)) ∧
    sepInSpan p.a (B • p.X 0 + A • p.X 1) ∧
    sepInSpan p.a (B • (H • p.X 2 + p.X 3) + A • p.X 4) := by
  let R := (p.n+1+1)*(p.n+1).factorial*p.B^(p.n+1)
  have hr : (R : ℝ) ≤ Nat.factorial 9 * m := by
    have h := p.dim
    have hfac : ((p.n+1+1).factorial : ℝ) ≤ Nat.factorial 9 := by
      exact_mod_cast Nat.factorial_le (show p.n+1+1 ≤ 9 by omega)
    unfold R
    rw [← Nat.factorial_succ,Nat.cast_mul,Nat.cast_pow]
    exact mul_le_mul hfac p.price (by positivity) (by positivity)
  have hcost' : Fintype.card (Option κ) * (R : ℝ) * δ < 1 / (2*(q.den : ℝ)) := by
    rw [Fintype.card_option,Nat.cast_add,Nat.cast_one]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hr (by positivity)) hδ) hcost
  have hu' : 2 * (|(1-z)*(H+1+z)| * (R : ℤ)) < (q.den : ℤ) := by
    rw [← mul_assoc]
    exact_mod_cast (mul_le_mul_of_nonneg_left hr
      (show (0 : ℝ) ≤ 2 * (↑|(1-z)*(H+1+z)| : ℝ) by positivity)).trans_lt hu
  let A := (1-z)*(H+1+z)
  let B := z*(z-1)
  let U := A • (Pi.single none 1 : Option κ → ℤ)
  let V := B • p.X 0 + A • p.X 1
  let W := B • (H • p.X 2 + p.X 3) + A • p.X 4
  have mem (Y : Option κ → ℤ) (hy : Y = U ∨ Y = V ∨ Y = W) : sepInSpan p.a Y := by
    apply sepIntegralSpan
    by_contra hn
    have hi : LinearIndependent ℂ (fun i => integralForm ℂ
        (Fin.cons (α := fun _ => Option κ → ℤ) Y p.a i)) := by
      convert p.lin.finCons hn using 1
      funext i
      cases i using Fin.cases <;> rfl
    obtain ⟨F,hF,hz,hb⟩ := sep_minor_form p.a Y hi p.B p.basis
    have hsize (i : Option κ) : |F (Pi.single i 1)| ≤ (R:ℤ) :=
      hb _ (by intro j; simp only [Pi.single_apply]; split <;> norm_num)
    have he : 2 * |F U| < (q.den : ℤ) := by
      unfold U
      rw [map_smul,smul_eq_mul,abs_mul]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hsize none) (abs_nonneg A)) (by norm_num)) hu'
    obtain ⟨h₀,h₁,h₂⟩ := sepDistance p.a U V W q hq R δ hδ hcost' p.s p.dist F hz hsize he
    apply hF
    rcases hy with h|h|h
    · rw [h]; exact h₀
    · rw [h]; exact h₁
    · rw [h]; exact h₂
  exact ⟨mem U (.inl rfl),mem V (.inr (.inl rfl)),mem W (.inr (.inr rfl))⟩

theorem u27_minor {κ : Type} [Fintype κ] [DecidableEq κ]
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
    (hb : B^(n+1) ≤ m) (hidx : S.index = m)
    (z H : ℤ) (hH : 0 < H+1) (hm : H+1 ≤ m)
    (ha : ∀ i j, (a i j).natAbs ≤ B)
    (s : Fin (n+1) → ℂ)
    (h : ∀ i, ‖(sepZ (2*Real.pi*Complex.I) z -
      (((z:ℂ)^2 + H*z)/(1+H)) • sepZ (2*Real.pi*Complex.I) 1) (e i).1 (e i).2 -
      ∑ j, s j * (a j i : ℂ)‖ ≤ 1 / 2^m)
    (q : ℚ) (hq : |4*Real.pi^2 - q| < 1 / (q.den : ℝ)^2)
    (hcost : (Fintype.card κ + 1 : ℝ) * (Nat.factorial 9 * (m:ℝ)) *
      ((m:ℝ)^1 / 2^m) < 1 / (2*(q.den : ℝ)))
    (hu : 2 * (↑|(1-z)*(H+1+z)| : ℝ) * (Nat.factorial 9 * (m:ℝ)) < q.den) :
    let A := (1-z)*(H+1+z)
    let C := z*(z-1)
    (S.map g.toAddMonoidHom ⊔ u26Sym N).index = 1 ∧ n+1 ≤ 8 ∧
    sepInSpan a (A • (Pi.single none 1 : Option κ → ℤ)) ∧
    sepInSpan a (C • sampleFive e 0 + A • sampleFive e 1) ∧
    sepInSpan a (C • (H • sampleFive e 2 + sampleFive e 3) + A • sampleFive e 4) := by
  have hchar := (u26_char S b U hU g M hg).2
  let Z := sepZ (2*Real.pi*Complex.I) b
  have hs : Z.transpose = Z := by
    apply Matrix.ext
    intro i j
    exact mul_comm _ _
  have ho := six_outside_span e he a S T hT Z hs (sepConditioned_of_sampleJets S Z U hU) g M hg hi
  have hd := sepSixDimension e a lin ho
  have price : (B : ℝ)^(n+1) ≤ m := by exact_mod_cast hb
  have dist : ∀ i, ‖((((1-z)*(H+1+z)) • (Pi.single none 1 : Option κ → ℤ)) i : ℂ) *
    (2*Real.pi*Complex.I)^2 +
    (((z*(z-1)) • sampleFive e 0 + ((1-z)*(H+1+z)) • sampleFive e 1) i : ℂ)*(2*Real.pi*Complex.I) +
    (((z*(z-1)) • (H • sampleFive e 2 + sampleFive e 3) + ((1-z)*(H+1+z)) • sampleFive e 4) i : ℂ) -
    ∑ j, ((1+(H:ℂ))*s j) * (a j i : ℂ)‖ ≤ (m:ℝ)^1 / 2^m := by
    have hpos : 0 < (H:ℝ)+1 := by exact_mod_cast hH
    have hp : (1:ℂ)+H ≠ 0 := by
      rw [add_comm]
      exact_mod_cast hH.ne'
    intro i
    have hx : (Pi.single none 1 : Option κ → ℤ) i = symmetricEntry 0 0 (e i).1 (e i).2 := by
      have hiff : i = none ↔ (e i).1 = 0 ∧ (e i).2 = 0 := by
        rw [← e.injective.eq_iff,he,Prod.ext_iff]
      simp [Pi.single_apply,symmetricEntry,hiff]
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, hx, sampleFive, ← mul_assoc]
    have hu := sample_expansion (2*Real.pi*Complex.I) z H hp (e i).1 (e i).2
    simp only [← mul_assoc] at hu
    rw [← hu]
    have hs : (∑ j, (1+(H:ℂ)) * s j * (a j i : ℂ)) = (1+(H:ℂ)) * ∑ j, s j * (a j i : ℂ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => mul_assoc _ _ _)
    rw [hs, ← mul_sub, norm_mul]
    have hn : ‖(1:ℂ)+H‖ ≤ (m:ℝ) := by
      rw [add_comm, ← Complex.ofReal_intCast, ← Complex.ofReal_one, ← Complex.ofReal_add,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
      exact_mod_cast hm
    refine (mul_le_mul hn (h i) (norm_nonneg _) (Nat.cast_nonneg m)).trans_eq ?_
    rw [← mul_div_assoc, mul_one, pow_one]
  let P : SepFull κ m z H ((m:ℝ)^1 / 2^m) :=
    ⟨n,B,hd,price,a,sampleFive e,lin,ho,ha,fun t i => symmetricFive_bound t _ _,
      fun j => (1+(H:ℂ))*s j,dist⟩
  exact ⟨hchar,by omega,u27_coeff P q hq (by positivity) hcost hu⟩

end
section
open Submodule Module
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
theorem u27_short {κ : Type} [Fintype κ] [DecidableEq κ]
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
    (hb : B^(n+1) ≤ m) (hidx : S.index = m)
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
  obtain ⟨_,hn,hx,hl,hc⟩ := u27_minor b e he a lin S T hT U hU g M hg hi hb hidx
    z H hH hm ha s h q hq hcost hu
  have hxx := shortXX a _ _ (mul_ne_zero (sub_ne_zero.mpr (Ne.symm hz1))
    (show H+1+z ≠ 0 by omega)) hx
  let Z := sepZ (2*Real.pi*Complex.I) b
  have hs : Z.transpose = Z := by
    apply Matrix.ext
    intro i j
    exact mul_comm _ _
  have ho := six_outside_span e he a S T hT Z hs (sepConditioned_of_sampleJets S Z U hU) g M hg hi
  have price : (B : ℝ)^(n+1) ≤ m := by exact_mod_cast hb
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

end
section
open Real
set_option maxHeartbeats 2400000 in
theorem u27_div {κ : Type} [Fintype κ] [DecidableEq κ]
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
    (hb : B^(n+1) ≤ m) (hidx : S.index = m)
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
    (hz : z ≠ 0) (hz1 : z ≠ 1) (hz2 : z ≠ -H-1)
    (hscale : 40320 * (m:ℝ) ^ (7/8 : ℝ) ≤ (m:ℝ) ^ (9/10 : ℝ))
    (hlarge : (⌊(m:ℝ) ^ (9/10 : ℝ)⌋₊ : ℤ) < |H|) :
    |(z : ℝ)| / (Int.gcd z (H+1) : ℝ) ≤ (m:ℝ) ^ (9/10 : ℝ) := by
  obtain ⟨F,_,bound,⟨j,hj⟩,eq,eq'⟩ :=
    u27_short b e he a lin S T hT U hU g M hg hi hb hidx z H hH hm ha s h q hq
      hcost hu hz hz1 hz2
  let u := fun t => F (sampleFive e t)
  have small (t : Fin 5) : |(u t : ℝ)| ≤ (m:ℝ) ^ (9/10 : ℝ) :=
    (bound (sampleFive e t) (fun i => symmetricFive_bound t (e i).1 (e i).2)).trans hscale
  have hnat : (u 3).natAbs ≤ ⌊(m:ℝ) ^ (9/10 : ℝ)⌋₊ := by
    apply Nat.le_floor
    rw [Nat.cast_natAbs, Int.cast_abs]
    exact small 3
  have hfour : |u 3| < |H| := by
    apply lt_of_le_of_lt _ hlarge
    have hn := Int.ofNat_le.mpr hnat
    simpa using hn
  by_contra! hgt
  exact hj (u26_div_zero hz u eq eq' (fun t => (small t).trans_lt hgt) hfour j)

end
open Asymptotics U25 U26
open scoped Classical

def NoLarge (κ : Type) [Fintype κ] [DecidableEq κ] (b : ℂ) (m : ℕ) (z : ℤ) : Prop :=
  let H := height m
  ∀ {N n B : ℕ} [NeZero N]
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
    (hb : B^(n+1) ≤ (S.map g.toAddMonoidHom ⊔
      AddSubgroup.closure (Set.range fun j i => (a j (e.symm i) : ZMod N))).index) (hidx : S.index = m)
    (ha : ∀ i j, (a i j).natAbs ≤ B)
    (s : Fin (n+1) → ℂ)
    (h : ∀ i, ‖(sepZ (2*Real.pi*Complex.I) z -
      (((z:ℂ)^2 + H*z)/(1+H)) • sepZ (2*Real.pi*Complex.I) 1) (e i).1 (e i).2 -
      ∑ j, s j * (a j i : ℂ)‖ ≤ 1 / 2^m), False

private theorem heightRange {m : ℕ} (hm : 2 ≤ (m : ℝ)) :
    0 < height m + 1 ∧ height m + 1 ≤ (m : ℤ) := by
  unfold height
  rw [sub_add_cancel]
  refine ⟨by positivity, ?_⟩
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ht := Real.log_nonneg (show 1 ≤ (m : ℝ) by linarith)
  have hp : 0 < (m : ℝ) := by linarith
  suffices (2 : ℝ)^exponent m ≤ m by
    unfold exponent at this
    exact_mod_cast this
  apply (Real.log_le_log_iff (by positivity) hp).mp
  rw [Real.log_pow]
  unfold exponent
  apply (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) hl.le).trans
  rw [mul_assoc,div_mul_cancel₀ _ hl.ne']
  linarith

private theorem gcdCover (m : ℕ) (z : ℤ) (hz : z ≠ 0)
    (hle : |(z : ℝ)| / (Int.gcd z (height m+1) : ℝ) ≤ (m : ℝ) ^ (9/10 : ℝ)) :
    exceptional m z := by
  let a := Int.gcd z (height m+1)
  have hd : (a : ℤ) ∣ z := Int.gcd_dvd_left _ _
  have hp : 0 < a := Nat.pos_of_ne_zero (by
    intro h
    rw [h,Nat.cast_zero,zero_dvd_iff] at hd
    exact hz hd)
  have ha : (a : ℤ) ∣ (2 : ℤ)^exponent m := by
    have h : (a : ℤ) ∣ height m+1 := Int.gcd_dvd_right _ _
    simpa only [height,sub_add_cancel,exponent] using h
  obtain ⟨v,hv⟩ := hd
  refine Or.inr (Or.inr (Or.inr ⟨a,hp,ha,v,hv,?_⟩))
  change |(z : ℝ)| / (a : ℝ) ≤ _ at hle
  have hp' : 0 < (a : ℝ) := by exact_mod_cast hp
  rw [hv,Int.cast_mul,Int.cast_natCast,abs_mul,abs_of_pos hp',
    mul_comm, mul_div_cancel_right₀ _ hp'.ne'] at hle
  have hb : v.natAbs ≤ cutoff m := Nat.le_floor (by
    rw [Nat.cast_natAbs,Int.cast_abs]
    exact hle)
  simpa using Int.ofNat_le.mpr hb

theorem separationLarge {p : ℕ} (hp : p.Prime) (b : ℂ) (hb : b.im ≠ 0) (d : ℕ) :
    ∃ (m : ℕ → ℕ) (C : ℝ), 0 < C ∧ Tendsto m atTop atTop ∧
      (∀ t, (m t).Coprime p) ∧
      ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (D : ℕ) (grid : ℕ → Finset ℤ),
        (∀ᶠ t in atTop, ∀ z ∈ grid t, |(z : ℝ)| ≤ (m t : ℝ)^D) →
        ((fun t => ((grid t).filter (exceptional (m t))).card : ℕ → ℝ)
          =o[atTop] (fun t => (m t : ℝ))) ∧
        ∀ᶠ t in atTop, RectPass b d (m t) C ∧
          ∀ z ∈ grid t, ¬ exceptional (m t) z → NoLarge κ b (m t) z := by
  obtain ⟨q,m,hm,hq,cost⟩ := sample_sequence hp
  obtain ⟨C,hC,rect⟩ := rectangular b hb d
  have hn : Tendsto m atTop atTop := tendsto_natCast_atTop_iff.mp hm
  refine ⟨m,C,hC,hn,fun t => (hq t).1,?_⟩
  intro κ _ _ D grid hg
  refine ⟨negligible hm grid,?_⟩
  filter_upwards [hn.eventually rect, hg, u26_div_scale hm,
    hm.eventually (eventually_ge_atTop 2),
    hm.eventually (eventually_ge_atTop ((Fintype.card κ : ℝ)+1)),
    hm.eventually (eventually_ge_atTop (Nat.factorial 9 : ℝ)),
    cost (D+2+(D+2)+2),cost (1+3)] with t hr hgrid scaleB h2 hc hf h1 h4
  refine ⟨hr,?_⟩
  intro z hz out
  have nz : z ≠ 0 := fun h => out (.inl h)
  have no : z ≠ 1 := fun h => out (.inr (.inl h))
  have ns : z ≠ -height (m t)-1 := by
    intro h
    apply out
    refine Or.inr (Or.inr (Or.inl ?_))
    rw [h]
    unfold height exponent
    ring
  obtain ⟨hpos,hle⟩ := heightRange h2
  obtain ⟨hcst,hu⟩ := sepFullBounds (z := z) D 1 (q t) (Fintype.card κ)
    h2 hc hf (hgrid z hz) h1.1 h4.2
  unfold NoLarge
  intro H N n B _ e he a lin S T _ hT U hU g M hgm hi hB hidx ha s h
  have hprice : B^(n+1) ≤ m t := hB.trans (recomputed_le S g _ hidx)
  apply out
  apply gcdCover _ _ nz
  exact u27_div b e he a lin S T hT U hU g M hgm hi hprice hidx z H hpos hle ha s h
    (q t) (hq t).2 hcst (by simpa only [Int.cast_abs,H,height] using hu)
    nz no ns scaleB.1 scaleB.2

#print axioms separationLarge
end Q484.Tensor.U27Large
