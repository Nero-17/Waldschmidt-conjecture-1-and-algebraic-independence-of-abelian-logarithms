import Q484.HeightFull.PurePool

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Height
open Q484.JointCrystal WeierstrassCurve.Affine Q484.Geometry Q484.Readout Filter

variable {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
  {W : WeierstrassCurve.Affine K}
local instance n18PrimeFact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

/-- FW Lemma 6.1 supplies openness for the non-CM curve. The exceptional
primes are independent of the normal field, the level and the marking. -/
theorem n18_pure (d : CurveBetti W L) (opened : IsOpen (Set.range d.tate))
    (B : Over (Spec (.of K))) [GrpObj B] [IsCommMonObj B]
    (b : schemePoints B (Over.mk (fieldSpecMap K L)) ≃+ Point (W.baseChange L))
    (hb : letI := weierstrassAction W L
          ∀ (g : L ≃ₐ[K] L) y, b (g • y) = g • b y) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ (M : Type) [Field M] [Algebra K M]
      [Algebra M L] [IsScalarTower K M L] [Normal K M] (N : ℕ) [NeZero N]
      (β : killedBy N (schemePoints B (Over.mk (fieldSpecMap K M))) ≃+ ZMod N × ZMod N)
      (h : p.val ∣ N) (A : (Mat2 (ZMod p.val))ˣ),
      ∃ g : M ≃ₐ[K] M, ∀ X : PureCopies (ZMod N),
      (pureRepresentation N β g X).1.map (ZMod.castHom h (ZMod p.val)) =
        A.val * X.1.map (ZMod.castHom h (ZMod p.val)) ∧
      (pureRepresentation N β g X).2.map (ZMod.castHom h (ZMod p.val)) =
        A.val * X.2.map (ZMod.castHom h (ZMod p.val)) := by
  filter_upwards [weierstrass_pure_open W
    (fun p => d.basis p.val p.property.ne_zero) d.tate opened d.tate_compare] with p hp
  intro M _ _ _ _ _ N _ β h A
  refine pure_full_image d B b hb β h ?_ A
  intro U
  obtain ⟨g,hg⟩ := hp U
  refine ⟨g,?_⟩
  have he := congrArg Prod.fst (hg 1 1)
  simp only [mul_one] at he
  exact he
end Q484.Height
