import Q484.HeightFull.TwistGlobal
import Q484.HeightFull.TwistSchemeRows
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.Height
open Q484.Geometry Q484.Readout IntegralTorus NormedSpace WeierstrassCurve.Affine
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

theorem twist_rational_data {p : ℕ} [Fact p.Prime]
    {K L C I J : Type} [Field K] [Field L] [Field C] [IsAlgClosed L] [CharZero K]
    [DecidableEq K] [DecidableEq L] [Algebra K L] [Algebra.IsAlgebraic K L]
    (ground : IntermediateField K L) [FiniteDimensional K ground]
    (embL : L →+* C) (localMap : ℚ_[p] →+* C)
    (U tq : J → ℚ_[p]) (hu : ∀ i, ‖U i‖ = 1) (ht : ∀ i, ‖tq i‖ ≤ twistRadius p)
    (W : WeierstrassCurve.Affine K) (P : I → W.Point) {B : ℕ} (bound : finiteKummerBound W L P B) :
    ∃ log : ℚ_[p] → ℚ_[p], log p = 0 ∧
      (∀ x y : ℚ_[p], x ≠ 0 → y ≠ 0 → log (x*y) = log x + log y) ∧
      (∀ y : ℚ_[p], ‖y‖ ≤ twistRadius p → log (exp y) = y) ∧
    ∃ (F : IntermediateField K L) (_ : FiniteDimensional K F), Normal K F ∧ ground ≤ F ∧
      (∀ N : ℕ, 0 < N → ∀ Q : I → Point (W.baseChange L),
        (∀ i, N • Q i = weierstrassBasePoint W L (P i)) →
        ∃ H : AddSubgroup (I → killedBy N (Point (W.baseChange L))),
          0 < H.index ∧ H.index ≤ Module.finrank K F * B ∧
          ∀ t ∈ H, ∃ g : weierstrassKernel W L N, g.val ∈ F.fixingSubgroup ∧ ∀ i,
            Point.map (W' := W) g.val.toAlgHom (Q i) - Q i = (t i).val) ∧
      ∃ (u : J → Fˣ) (r : ℝ), (∀ i, u i ^ twistOrder p = 1) ∧
        (∀ i, ‖log (U i) + tq i‖ < r) ∧ r < (p : ℝ) ^ (-(1 : ℝ) / ((p : ℝ) - 1)) ∧
        ∀ σ : L →+* C, (∀ a : F, σ (algebraMap F L a) = embL (algebraMap F L a)) →
          ∀ i, localMap (U i) / σ (algebraMap F L (u i : F)) * localMap (exp (tq i)) =
            localMap (exp (log (U i) + tq i)) := by
  obtain ⟨log,hpow,hinv⟩ := twist_normalized_exists p
  obtain ⟨hp,_,hm,hpwr,hi⟩ := twistGlobal_properties log hpow hinv
  have hr : 0 < twistRadius p := by
    have : 0 < p := (Fact.out : p.Prime).pos
    unfold twistRadius
    split <;> positivity
  exact ⟨twistGlobal log,hp,hm,hi,twist_normalized_field ground embL localMap (twistGlobal log)
    hpwr ⟨twistRadius p,hr,fun y h => hi y h.le⟩ U tq hu ht W P bound⟩

variable {K L I J C : Type} [Field K] [Field L] [Algebra K L] [Field C]
    {G B : Over (Spec (.of K))} [GrpObj G] [IsCommMonObj G] [GrpObj B] [IsCommMonObj B]
    {S : J → Over (Spec (.of K))} [∀ j, GrpObj (S j)] [∀ j, IsCommMonObj (S j)]

theorem twist_scheme_quotient {p : ℕ} [Fact p.Prime]
    (a : I → (G ⟶ B)) [∀ i, IsMonHom (a i)]
    (f : ∀ j, G ⟶ S j) [∀ j, IsMonHom (f j)]
    (c : schemeTorus K J ⟶ G) (incl : ∀ j, schemeTorus K Unit ⟶ S j)
    (proj : ∀ i, c ≫ a i = 1)
    (axes : ∀ j, c ≫ f j = torusProjection K J j ≫ incl j)
    (R : schemePoints G (Over.mk (𝟙 (Spec (.of K))))) (ω : J → Kˣ)
    (embL : L →+* C) (localMap : ℚ_[p] →+* C)
    (log : ℚ_[p] → ℚ_[p]) (U tq : J → ℚ_[p])
    (ht : ∀ σ : L →+* C, (∀ a : K, σ (algebraMap K L a) = embL (algebraMap K L a)) →
          ∀ i, localMap (U i) / σ (algebraMap K L (ω i : K)) * localMap (exp (tq i)) =
            localMap (exp (log (U i) + tq i)))
    (ratio : (L →+* C) → ∀ j, fieldRows (S j) L → C)
    (scale : ∀ σ j (x : fieldRows (S j) L) (t : Lˣ),
      ratio σ j (x + Additive.ofMul (unitPoint K L Unit (fun _ => Additive.ofMul t) ≫ incl j)) =
        ratio σ j x * σ (t : L))
    (initial : ∀ σ : L →+* C, (∀ a : K, σ (algebraMap K L a) = embL (algebraMap K L a)) →
      ∀ j, ratio σ j (mapFieldPoints (f j) (restrictPoints G (fieldPointArrow K L) R)) =
        localMap (U j) * localMap (exp (tq j))) :
    ∃ R' : schemePoints G (Over.mk (𝟙 (Spec (.of K)))),
      (∀ i, mapFieldPoints (a i) (restrictPoints G (fieldPointArrow K L) R') =
        mapFieldPoints (a i) (restrictPoints G (fieldPointArrow K L) R)) ∧
      ∀ σ : L →+* C, (∀ a : K, σ (algebraMap K L a) = embL (algebraMap K L a)) →
        ∀ j, ratio σ j (mapFieldPoints (f j) (restrictPoints G (fieldPointArrow K L) R')) =
          localMap (exp (log (U j) + tq j)) := by
  obtain ⟨R',h,h'⟩ := twist_scheme_rows (L := L) a f c incl proj axes R ω
  refine ⟨R',h,?_⟩
  intro σ hσ j
  rw [h',scale,initial _ hσ,← ht _ hσ j]
  change localMap _ * localMap _ * σ (algebraMap K L ((↑((ω j)⁻¹) : K))) = _
  rw [Units.val_inv_eq_inv_val,map_inv₀,map_inv₀,div_eq_mul_inv,mul_right_comm]
#print axioms twist_rational_data
#print axioms twist_scheme_quotient
end
end Q484.Height
