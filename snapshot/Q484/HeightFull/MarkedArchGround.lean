import Q484.HeightFull.MarkedOrbitSchemeScale
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Height Q484.Height.MarkedUnit
open Q484.Height.IntegralTorus Q484.Height.MarkedProjectionData Q484.AddSection
open scoped CategoryTheory.MonObj Classical
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {L I : Type} [Field L] {K : I → Type} {A : AbelianVariety L}

theorem markedArchGround
    (G : Over (Spec (.of L))) [GrpObj G] [IsCommMonObj G]
    (T : ∀ i, K i → Over (Spec (.of L))) [∀ i j, GrpObj (T i j)] [∀ i j, IsCommMonObj (T i j)]
    (toBase : ∀ i j, T i j ⟶ A.variety) [∀ i j, IsMonHom (toBase i j)]
    (liftT : ∀ i j, G ⟶ T i j) [∀ i j, IsMonHom (liftT i j)]
    (Rstar : schemePoints G (fieldSource L))
    (inc : ∀ i j, schemeTorus L Unit ⟶ T i j)
    (κ₀ : ∀ i j, (markedGroundMap (toBase i j)).ker ≃+ Additive Lˣ)
    (hi₀ : ∀ i j a, ((κ₀ i j).symm a).val.toMul = unitSections L Unit (fun _ => a) ≫ inc i j)
    (s₀ : ∀ i j, A.points → schemePoints (T i j) (fieldSource L))
    (hs₀ : ∀ i j a, markedGroundMap (toBase i j) (s₀ i j a) = a)
    (F : Type) [Field F] [Algebra L F] (N : ℕ)
    (Q : schemePoints G (Over.mk (fieldSpecMap L F)))
    (div : N • Q = restrictPoints G (fieldPointArrow L F) Rstar) :
    let pr := fun i j => mapFieldPoints (L:=F) (toBase i j)
    let lift := fun i j => mapFieldPoints (L:=F) (liftT i j)
    ∀ (κ : ∀ i j, (pr i j).ker ≃+ Additive Fˣ)
      (sec : ∀ i j, A.pointsOver F → schemePoints (T i j) (Over.mk (fieldSpecMap L F)))
      (hsec : ∀ i j a, pr i j (sec i j a) = a),
      (∀ i j a, ((κ i j).symm a).val.toMul = unitPoint L F Unit (fun _ => a) ≫ inc i j) →
      (∀ i j b, restrictPoints (T i j) (fieldPointArrow L F) (s₀ i j b) =
        sec i j (restrictPoints A.variety (fieldPointArrow L F) b)) →
      ∀ (r : ZMod N) (Y : Bool → Fin 2 → A.pointsOver F) (i : I) (j : K i),
      hpMarkedTor pr κ sec hsec (fun i k => lift i k) r (N • Q) Y (.inl i) j =
        algebraMap L F (markedCoordinate (markedGroundMap (toBase i j)) (κ₀ i j)
          (s₀ i j) (hs₀ i j) (markedGroundMap (liftT i j) Rstar) : L) := by
  intro pr lift κ sec hsec hi same r Y i j
  change (markedCoordinate (pr i j) (κ i j) (sec i j) (hsec i j)
    (mapFieldPoints (liftT i j) (N • Q)) : F) = _
  rw [div,← markedOrbitNatural F (liftT i j) Rstar]
  have h := markedCoordinate_baseChange (markedGroundMap (toBase i j)) (κ₀ i j)
    (s₀ i j) (hs₀ i j) (pr i j) (κ i j) (sec i j) (hsec i j) (algebraMap L F)
    (restrictPoints A.variety (fieldPointArrow L F)) (restrictPoints (T i j) (fieldPointArrow L F))
    (by
      intro a
      apply Additive.toMul.injective
      change fieldPointArrow L F ≫ ((κ₀ i j).symm (Additive.ofMul a)).val.toMul = _
      rw [hi₀,← Category.assoc,hpUnitBaseChange,hi]
      rfl)
    (markedGroundMap (liftT i j) Rstar) (markedOrbitNatural F (toBase i j) _) (same i j _)
  exact congrArg Units.val h

#print axioms markedArchGround
end Q484.HeightFull
