import U16MordellRegulatorRows
import Q484.Height.Descent
import Q484.Signed.Recovery

namespace Q484.Signed
open Module Q484.Height
open scoped Matrix Classical TensorProduct
noncomputable section

variable (Wq : WeierstrassCurve.Affine ℚ) [Module.Finite ℤ Wq.Point]
local notation "MW" => (ℚ ⊗[ℤ] Wq.Point)
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

/- U16_b 3693–3702 在同一 reg 的两配对处调用 u16MWRecoverMarked。
原链须以实际标记域 K 消去 hlog、hH、hdm、hratio 和余子式非零 hminor，
并提供原点列及 raw。这里只证明条件恢复，不借用 U16_a。 -/
theorem u16MWRecoverMarked (K : Type) [Field K]
    {L W : Type} {p : ℕ} [Fact p.Prime] [Field L] [CharZero L] [Algebra K L]
    [AddCommGroup W] [Module L W]
    (base : Basis (Fin (finrank ℤ Wq.Point)) ℤ (Wq.Point ⧸ Submodule.torsion ℤ Wq.Point))
    (points : Fin (finrank ℤ Wq.Point) → Wq.Point)
    (lifted : ∀ i, (Submodule.torsion ℤ Wq.Point).mkQ (points i) = base i)
    (incl : ℚ_[p] →ₐ[ℚ] L) (q : Wq.Point →+ ℚ_[p]) {height : Wq.Point → ℚ_[p]}
    {localHeight : Wq.Point → ℚ_[p]} (hhgt : BernardiNormalized localHeight height)
    (hrank : 0 < finrank ℤ Wq.Point)
    (hp : 2 < p) (a : ℤ) (ha : (p : ℤ) ∣ a)
    (A B C D : ℚ_[p]) (ht : A + D = (a : ℚ_[p]) / p)
    (hd : A * D - B * C = 1 / (p : ℚ_[p]))
    (F : Module.End L W) (ω η : W)
    (hω : F ω = incl A • ω + incl B • η)
    (hη : F η = incl C • ω + incl D • η)
    (basis : W ≃ₗ[L] (Fin 2 → L)) (bω : basis ω = ![1,0]) (bη : basis η = ![0,1])
    (α β : L) (hs : α + β = (a : L)) (hm : α * β = (p : L))
    (d₀ : ℚ_[p]) (hd₀ : d₀ ≠ 0)
    (pair : W →ₗ[L] W →ₗ[L] L) (pω : pair ω ω = 0) (pη : pair η η = 0)
    (pωη : pair ω η = incl d₀) (pηω : pair η ω = -incl d₀)
    (reg : W)
    (raw : regulatorPairing (mordellLog q incl) (mordellHeight hhgt incl) ω η pair
      ((mordell_basis Wq.Point base points lifted).choose.map (Submodule.topEquiv).symm)
      reg ((Submodule.span ℤ (Set.range points)).toAddSubgroup.index : L)) :
    let m := (Submodule.span ℤ (Set.range points)).toAddSubgroup.index
    let d := incl d₀
    let P := fun i => points (finCongr (mordell_finrank Wq.Point) i)
    let logs := fun i => incl (q (P i))
    let H := Matrix.of fun i j => incl (heightPolar height (P i) (P j))
    let M := signedMatrix (p : ℚ_[p]) (a : ℚ_[p])
    let c := fun i => signedSlope A B (M i 0) (M i 1)
    let ratio := fun i => incl (M i 1) / incl (M i 0)
    let S := (⊥ : IntermediateField K L)
    let t := (-2 / d)^Fintype.card (Fin (finrank ℚ MW)) / (m : L)^2
    let b := dotProduct logs (H.adjugate.mulVec logs)
    let V := fun i => pair reg (η + incl (c i) • ω) / pair ω (η + incl (c i) • ω)
    let slope := fun i => (V i / t - H.det) / b
    let recoveredB := (ratio 1 - ratio 0) / (slope 0 - slope 1)
    (∀ i, logs i ∈ S) → (∀ i j, H i j ∈ S) → d ∈ S → (∀ i, ratio i ∈ S) → b ≠ 0 →
    t ≠ 0 ∧ ratio 0 ≠ ratio 1 ∧
    (∃ x y : L, reg = x • ω + y • F ω ∧ ∀ i,
      incl (M i 0) ≠ 0 ∧ pair ω (η + incl (c i) • ω) ≠ 0 ∧
      x + ratio i * y = V i ∧ V i = t * (H.det + incl (c i) * b) ∧
      slope i = incl (c i)) ∧
    recoveredB = incl B ∧ (∀ i, ratio i + slope i * recoveredB = incl A) ∧
    IntermediateField.adjoin K {V 0, V 1} = IntermediateField.adjoin K {incl A, incl B} := by
  intro m d P logs H M c ratio S t b V slope recoveredB hlog hH hdm hratio hminor
  obtain ⟨_,mn,dn,bn,_,sep,x,y,coord,rows⟩ :=
    u16MordellRegulatorRows Wq base points lifted incl q hhgt hrank hp a ha A B C D ht hd
      F ω η hω hη basis bω bη α β hs hm d₀ hd₀ pair pω pη pωη pηω reg raw
  have Bn : incl B ≠ 0 := (map_ne_zero_iff _ incl.injective).mpr bn
  have tn : t ≠ 0 :=
    div_ne_zero (pow_ne_zero _ (div_ne_zero (by norm_num) dn)) (pow_ne_zero _ mn)
  have ci (i : Fin 2) : incl (c i) = (incl A - ratio i) / incl B := by
    unfold c signedSlope ratio
    rw [map_div₀, map_sub, map_div₀]
  have distinct : ratio 0 ≠ ratio 1 := by
    intro eq
    apply sep
    apply incl.injective
    change incl (c 0) = incl (c 1)
    rw [ci, ci, eq]
  have val (i : Fin 2) : V i = t * (H.det + incl (c i) * b) := by
    refine (rows i).2.2.1.trans ?_
    change ((-2 / d) • (H + incl (c i) • Matrix.vecMulVec logs logs)).det / (m : L)^2 = _
    rw [Matrix.det_smul, pencil_det, mul_div_right_comm] <;> rfl
  have rv (i : Fin 2) : V i = regulatorValue H.det b t (incl A) (incl B) (ratio i) := by
    rw [val, ci] <;> rfl
  have sl (i : Fin 2) : slope i = (incl A - ratio i) / incl B := by
    unfold slope
    rw [rv]
    exact recover_slope tn hminor
  have rb : recoveredB = incl B := by
    unfold recoveredB
    rw [sl, sl]
    exact recover_frobenius Bn distinct
  refine ⟨tn, distinct, ⟨x,y,coord,?_⟩, rb, ?_, ?_⟩
  · intro i
    obtain ⟨⟨u,hu,eu⟩,den,vi,ri⟩ := rows i
    have un : M i 0 ≠ 0 := by
      change (u : ℚ_[p]) = M i 0 at eu
      rw [← eu]
      exact PadicInt.coe_ne_zero.mpr hu.ne_zero
    have nonzero : incl (M i 0) ≠ 0 := (map_ne_zero_iff _ incl.injective).mpr un
    refine ⟨nonzero,den,?_,val i,(sl i).trans (ci i).symm⟩
    apply mul_left_cancel₀ nonzero
    unfold ratio
    rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ nonzero]
    exact ri.trans (congrArg (fun v => incl (M i 0) * v) vi.symm)
  · intro i
    rw [rb, sl, div_mul_cancel₀ _ Bn, add_sub_cancel]
  · obtain ⟨ha₀,hb₀⟩ := pencil_coefficients_mem S.toSubfield H logs hH hlog
    have two : (2 : L) ∈ S := by simp
    have tm : t ∈ S := S.div_mem (_root_.pow_mem (S.div_mem (S.neg_mem two) hdm) (Fintype.card (Fin (finrank ℚ MW))))
      (_root_.pow_mem (S.natCast_mem m) (2 : ℕ))
    rw [rv, rv]
    exact signed_field_eq (K := K) ha₀ hb₀ tm (hratio 0) (hratio 1) tn hminor Bn distinct

#print axioms u16MWRecoverMarked
end
end Q484.Signed
