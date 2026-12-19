import Q484.Crystal.RealVeluFourCorrection23

namespace Q484.Crystal.NeroFirstCopy
open Q484.Height Q484.MixedSlots Q484.CrystalFull WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical
set_option maxHeartbeats 4500000

theorem firstDeuringRealVeluReduceNormalize23 {k : Type} [Field k] [DecidableEq k]
    [Infinite k] [IsAlgClosed k] [CharP k 3] [PerfectRing k 3]
    (U : WeierstrassCurve k) [U.IsElliptic]
    (hu : U = ⟨0,0,0,-1,0⟩) (a : k) (ha : a ^ 2 = -1)
    {α : Type} (spec : α → WeierstrassCurve k) [∀ z, (spec z).IsElliptic]
    (ss : ∀ z (P : (spec z).toAffine.Point), (3 : ℕ) • P = 0 → P = 0)
    (z : α) [DecidableEq (spec z).toAffine.FunctionField] [DecidableEq U.toAffine.FunctionField]
    (count : TraceTorsionCount.{0} 3) (mul : TraceMultiplyDegree 3 U.toAffine)
    (law : TraceGenericFiber k)
    {F L O : Type} [Field F] [Field L] [Algebra F L] [IsGalois F L] [DecidableEq L]
    [CommRing O] (ι : O →+* L) (inj : Function.Injective ι) (red : O →+* k)
    (E : WeierstrassCurve.Affine F) [E.IsElliptic]
    (r : Point (E.baseChange L) →+ (spec z).toAffine.Point)
    (good : ∃ e : killedBy 4900 (Point (E.baseChange L)) ≃+ killedBy 4900 (spec z).toAffine.Point,
      ∀ x, (e x).val = r x.val)
    (ground : ∀ P : Point (E.baseChange L), (4900 : ℕ) • P = 0 →
      ∀ b, ∃ y : F, algebraMap F L y = affineCoords _ P b)
    (integral : ∀ P : Point (E.baseChange L), (4900 : ℕ) • P = 0 → P ≠ 0 →
      ∃ x : O, ι x = affineCoords _ P false ∧ red x = affineCoords (spec z).toAffine (r P) false) :
    let ζ := (specialN7ZetaEnd U hu).val
    let J := (specialN7JEnd U hu a ha).val
    let β := firstPeriodPointMaps J (firstPeriodPointW ζ)
    let src := (specialN7Identify (show spec z = spec z from rfl)).trans (specialN7Pick spec U hu ss z)
    ∃ (H : Fin 4 → AddSubgroup (Point (E.baseChange L))) (inst : ∀ j, Fintype (H j)),
      letI : ∀ j, Fintype (H j) := inst
      (∀ j x, x ∈ H j ↔ (4900 : ℕ) • x = 0 ∧ β j (src (r x)) = 0) ∧
      (∀ j, Nat.card (H j) = firstDenominator j ^ 2) ∧
      (∀ j, ∃ f : H j ≃+ ((β j).comp src.toAddMonoidHom).ker,
        ∀ x, (f x).val = r x.val) ∧
      ∃ S : Fin 4 → F, ∀ j,
        (∑ x ∈ Finset.univ.erase (0 : H j), affineCoords (E.baseChange L) x.val false) =
          algebraMap F L (S j) ∧
        ∃ s : O, ι s = algebraMap F L (S j) ∧
          red s = (∑ x ∈ Finset.univ.erase (0 : H j), affineCoords (spec z).toAffine (r x.val) false) ∧
          (∀ t : O, ι t = algebraMap F L (S j) → t = s) ∧
          let φ := (β j).comp src.toAddMonoidHom
          ∃ (A : TraceAtlas (spec z).toAffine) (C : TraceAtlas U.toAffine)
            (pull : U.toAffine.FunctionField →ₐ[k] (spec z).toAffine.FunctionField),
            tracePullEval A φ pull ∧
            (letI := pull.toRingHom.toAlgebra
             Module.finrank U.toAffine.FunctionField (spec z).toAffine.FunctionField =
               firstDenominator j ^ 2) ∧
            Finite φ.ker ∧ Nat.card φ.ker = firstDenominator j ^ 2 ∧
            ∃ a b c d e : k, a ≠ 0 ∧ c ≠ 0 ∧ c^2 = a^3 ∧
              ∀ P : (spec z).toAffine.Point, φ P ≠ 0 →
              (∑ i : H j, affineCoords (spec z).toAffine (P + r i.val) false) - red s =
                a * affineCoords U.toAffine (φ P) false + (b - red s) ∧
              (∑ i : H j, affineCoords (spec z).toAffine (P + r i.val) true) =
                c * affineCoords U.toAffine (φ P) true + d * affineCoords U.toAffine (φ P) false + e := by
  intro ζ J β src
  obtain ⟨H,inst,hH,card,equiv,S,sums⟩ :=
    firstDeuringRealVeluFourCorrection23 U hu a ha spec ss z count ι inj red E r good ground integral
  letI : ∀ j, Fintype (H j) := inst
  refine ⟨H,inst,hH,card,equiv,S,?_⟩
  intro j
  obtain ⟨sum,s,hs,hred,uniq⟩ := sums j
  refine ⟨sum,s,hs,hred,uniq,?_⟩
  intro φ
  obtain ⟨A,C,pull,ev,degree,fin,ker,_,a₀,b₀,c₀,d₀,e₀,ha₀,hc₀,rel,pts⟩ :=
    firstDeuringRealVeluSpecNormalizeN7 U hu a ha spec ss z j count mul law r (H j) good (hH j)
  refine ⟨A,C,pull,ev,degree,fin,ker,a₀,b₀,c₀,d₀,e₀,ha₀,hc₀,rel,?_⟩
  intro P hp
  rw [hred]
  exact pts P hp

#print axioms firstDeuringRealVeluReduceNormalize23
end Q484.Crystal.NeroFirstCopy
