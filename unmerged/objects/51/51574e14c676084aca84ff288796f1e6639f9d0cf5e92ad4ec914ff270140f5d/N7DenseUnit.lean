import Q484.HeightFull.ActualUUUComplexTests
import Q484.HeightFull.ActualUUUAdd
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AffineSpace MonoidalCategory
open Q484.Geometry ActualVectorAtlas Q484.Height Q484.HeightGrid
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option quotPrecheck false
variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
  {X : Over (Spec (.of K))}
variable {U : A.variety.left.Opens} {i : 𝔸(Unit; U.toScheme) ⟶ X.left}
  {uniform : ℂ →+ A.pointsOver ℂ} {m : X ⊗ X ⟶ X}
  {S D P Y ζ : ℂ → ℂ} (disc : SlopeDisc S D P Y ζ ⊤)
  (simple : ∀ z, S z = 0 → deriv S z ≠ 0)
  (sumRule : ∀ {x y : (Over.mk (fieldSpecMap K ℂ)) ⟶ X} {u v a b : ℂ},
    readU (A:=A) (X:=X) U i uniform x u a → readU (A:=A) (X:=X) U i uniform y v b →
    S u ≠ 0 → S v ≠ 0 → S (u+v) ≠ 0 → P u ≠ P v →
    readU (A:=A) (X:=X) U i uniform (plus m x y) (u+v) (a+b-coverSlope P Y u v))

variable (π : X ⟶ A.variety)
open CartesianMonoidalCategory

local notation "C₀" => Over.mk (fieldSpecMap K ℂ)
theorem n7ReadUnique (sq : IsPullback (𝔸(Unit; U.toScheme) ↘ U.toScheme) i U.ι π.left)
    {x : C₀ ⟶ X} {u a b : ℂ}
    (ha : readU (A:=A) (X:=X) U i uniform x u a)
    (hb : readU (A:=A) (X:=X) U i uniform x u b) : a = b := by
  obtain ⟨p,hp,ha⟩ := ha
  obtain ⟨q,hq,hb⟩ := hb
  have eq := (cancel_mono U.ι).mp (hp.trans hq.symm)
  subst q
  have H : homOfVector p (fun _ : Unit => picGeoComplexRing.symm a) =
      homOfVector p (fun _ : Unit => picGeoComplexRing.symm b) := by
    apply sq.hom_ext
    · rw [homOfVector_over,homOfVector_over]
    · exact ha.trans hb.symm
  have h := congrArg (fun f : Spec (.of ℂ) ⟶ 𝔸(Unit; U.toScheme) =>
    f.appTop (coord U.toScheme ())) H
  simp only [homOfVector_appTop_coord] at h
  exact picGeoComplexRing.symm.injective h

include disc sumRule in
theorem n7DenseUnit [Smooth π.left] [Smooth X.hom] [IsReduced (X ⊗ X).left]
    [IsSeparated X.hom]
    (sq : IsPullback (𝔸(Unit; U.toScheme) ↘ U.toScheme) i U.ι π.left)
    (onto : Function.Surjective uniform) (kernel : ∀ u, S u = 0 ↔ uniform u = 0)
    (away : (0 : A.pointsOver ℂ).toMul.left (⊥ : PrimeSpectrum ℂ) ∉ U)
    (hd : Dense (U : Set A.variety.left))
    (unitMap : 𝟙_ (Over (Spec (.of K))) ⟶ X)
    (he : (SemiCartesianMonoidalCategory.toUnit C₀ ≫ unitMap) ≫ π = 1)
    (base : m ≫ π = (fst X X ≫ π) * (snd X X ≫ π))
    (idem : plus m (SemiCartesianMonoidalCategory.toUnit C₀ ≫ unitMap) (SemiCartesianMonoidalCategory.toUnit C₀ ≫ unitMap) = SemiCartesianMonoidalCategory.toUnit C₀ ≫ unitMap)
    (comm : ∀ x y : C₀ ⟶ X, plus m x y = plus m y x)
    (assoc : ∀ x y z : C₀ ⟶ X, plus m (plus m x y) z = plus m x (plus m y z)) :
    ∀ x : C₀ ⟶ X, plus m (SemiCartesianMonoidalCategory.toUnit C₀ ≫ unitMap) x = x := by
  let e := SemiCartesianMonoidalCategory.toUnit C₀ ≫ unitMap
  change e ≫ π = 1 at he
  change plus m e e = e at idem
  have proj (x : C₀ ⟶ X) : plus m e x ≫ π = x ≫ π := by
    rw [plus,Category.assoc,base,MonObj.comp_mul,← Category.assoc,
      ← Category.assoc (lift _ _) (snd _ _),lift_fst,lift_snd,he,one_mul]
  have nz (u : ℂ) (hu : (uniform u).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ U) : S u ≠ 0 := by
    intro h
    rw [(kernel u).mp h] at hu
    exact away hu
  have test : ComplexTest (fun p : C₀ ⟶ X ⊗ X => plus m e (p ≫ fst X X) = p ≫ fst X X) := by
    apply complexTestPair π U hd
    intro p
    let x := p ≫ fst X X
    let y := p ≫ snd X X
    let z := plus m e y
    try dsimp only
    intro hx hy hp hq

    obtain ⟨u,hu⟩ := onto (Additive.ofMul (x ≫ π))
    obtain ⟨v,hv⟩ := onto (Additive.ofMul (y ≫ π))
    have ex : p ≫ fst X X ≫ π = (uniform u).toMul :=
      (Category.assoc p (fst X X) π).symm.trans (congrArg Additive.toMul hu.symm)
    have ey : p ≫ snd X X ≫ π = (uniform v).toMul :=
      (Category.assoc p (snd X X) π).symm.trans (congrArg Additive.toMul hv.symm)
    have add : (uniform (u+v)).toMul = (uniform u).toMul * (uniform v).toMul :=
      congrArg Additive.toMul (map_add uniform u v)
    have sub : (uniform (u-v)).toMul = (uniform u).toMul / (uniform v).toMul :=
      congrArg Additive.toMul (map_sub uniform u v)
    rw [ex] at hx
    rw [ey] at hy
    rw [ex,ey,← add] at hp
    rw [ex,ey,← sub] at hq
    have ux : x ≫ π = (uniform u).toMul := congrArg Additive.toMul hu.symm
    have vy : y ≫ π = (uniform v).toMul := congrArg Additive.toMul hv.symm
    obtain ⟨a,ha⟩ := actualUUUExistsMem (A:=A) (uniform:=⇑uniform) π sq hx ux
    obtain ⟨b,hb⟩ := actualUUUExistsMem (A:=A) (uniform:=⇑uniform) π sq hx ((proj x).trans ux)
    obtain ⟨c,hc⟩ := actualUUUExistsMem (A:=A) (uniform:=⇑uniform) π sq hy ((proj y).trans vy)
    have diff := actualUUUXne disc (nz u hx) (nz v hy) (nz _ hp) (nz _ hq)
    have first := sumRule ha hc (nz u hx) (nz v hy) (nz _ hp) diff
    have other := sumRule hb hc (nz u hx) (nz v hy) (nz _ hp) diff
    have cancel : plus m (plus m e x) z = plus m x z := by
      rw [comm e x,assoc x e z]
      unfold z
      rw [← assoc e e y,idem]
    change readU (A:=A) (X:=X) U i uniform (plus m (plus m e x) z) (u+v) (b+c-coverSlope P Y u v) at other
    rw [cancel] at other
    have eq := n7ReadUnique π sq first other
    have ab : a = b := by linear_combination eq
    subst b
    exact actualUUUSeparate hb ha
  intro x
  let t := SemiCartesianMonoidalCategory.toUnit (X ⊗ X)
  have eq : plus m (t ≫ unitMap) (fst X X) = fst X X := by
    apply testEq
    have ht (p : C₀ ⟶ X ⊗ X) : p ≫ t ≫ unitMap = e := by
      rw [← Category.assoc,show p ≫ t = SemiCartesianMonoidalCategory.toUnit C₀ from Subsingleton.elim _ _]
    simpa only [plus_pre,ht] using test
  have h := congrArg (fun f : X ⊗ X ⟶ X => lift x x ≫ f) eq
  have ht : lift x x ≫ t ≫ unitMap = e := by
    rw [← Category.assoc,show lift x x ≫ t = SemiCartesianMonoidalCategory.toUnit C₀ from Subsingleton.elim _ _]
  simpa only [plus_pre,ht,lift_fst] using h

#print axioms n7DenseUnit
end Q484.HeightFull

