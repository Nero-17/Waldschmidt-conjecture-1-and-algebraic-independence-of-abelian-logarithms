import Q484.HeightFull.ActualUUUOpen
import Q484.HeightFull.ActualUUUSecant
import Q484.HeightFull.ActualUUVBase
namespace Q484.HeightFull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.AffineSpace MonoidalCategory
open Q484.Geometry ActualVectorAtlas Q484.Height Q484.HeightGrid
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option quotPrecheck false
variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
  {E : Scheme.{0}} (π : E ⟶ A.variety.left)
local notation "σ" => A.variety.hom
local notation "X₀" => (Over.mk (π ≫ σ))
local notation "T" => (Over.mk (fieldSpecMap K ℂ))
variable {U V : A.variety.left.Opens}
  {i : 𝔸(Unit; U.toScheme) ⟶ E} {j : 𝔸(Unit; V.toScheme) ⟶ E}
  {uniform : ℂ → A.pointsOver ℂ}

open CartesianMonoidalCategory

theorem actualUUUTangentIdentity {R : Type} [CommRing R] (x y X Y a b : R)
    (hp : y^2=x^3+a*x+b) (hq : Y^2=X^3+a*X+b)
    (unit : IsUnit (Y+y)) :
    ∃ z : R, z*(Y+y) = -(X^2+X*x+x^2+a) ∧ z*(X-x) = y-Y := by
  obtain ⟨d,hd⟩ := unit.exists_right_inv
  let z := -(X^2+X*x+x^2+a)*d
  have h : z*(Y+y) = -(X^2+X*x+x^2+a) := by
    unfold z
    rw [mul_assoc,mul_comm d,hd,mul_one]
  refine ⟨z,h,?_⟩
  have eq : (z*(X-x))*(Y+y) = (y-Y)*(Y+y) := by
    linear_combination (X-x)*h + hq - hp
  have he := congrArg (fun v => v*d) eq
  simp only [mul_assoc,hd,mul_one] at he
  exact he

theorem actualUUUTangentDiagonal {g₂ g₃ x y : ℂ}
    [(markedShort g₂ g₃).IsElliptic]
    (p : (markedShort g₂ g₃).Nonsingular x y)
    (h : (2 : ℕ) • WeierstrassCurve.Affine.Point.some x y p ≠ 0) : y+y ≠ 0 := by
  rw [two_smul] at h
  exact (actualUUUPoint p p h).resolve_left (not_not.mpr (sub_self x))

theorem actualUUUTangentOpen {L : (pullback σ σ).Opens}
    (f g : L.toScheme ⟶ U.toScheme)
    (hf : f ≫ U.ι = L.ι ≫ pullback.fst σ σ)
    (hg : g ≫ U.ι = L.ι ≫ pullback.snd σ σ)
    (ξ yCoord : Γ(U.toScheme,⊤)) (a b : Γ(L.toScheme,⊤))
    (ef : (f.appTop yCoord)^2=(f.appTop ξ)^3+a*f.appTop ξ+b)
    (eg : (g.appTop yCoord)^2=(g.appTop ξ)^3+a*g.appTop ξ+b) :
    ∃ (B : (pullback σ σ).Opens) (p : B.toScheme ⟶ L.toScheme)
      (c : BaseCorrection U V σ B),
      p ≫ L.ι = B.ι ∧ c.first = .inl (p ≫ f) ∧ c.secondInput = .inl (p ≫ g) ∧
      c.value * ((p ≫ g).appTop ξ-(p ≫ f).appTop ξ) =
        (p ≫ f).appTop yCoord-(p ≫ g).appTop yCoord ∧
      c.value * ((p ≫ g).appTop yCoord+(p ≫ f).appTop yCoord) =
        -(((p ≫ g).appTop ξ)^2+(p ≫ g).appTop ξ*(p ≫ f).appTop ξ+
          ((p ≫ f).appTop ξ)^2+p.appTop a) ∧
      ∀ w : Spec (.of ℂ) ⟶ L.toScheme,
        picGeoComplexRing ((w ≫ g).appTop yCoord) + picGeoComplexRing ((w ≫ f).appTop yCoord) ≠ 0 →
        ∃ t : Spec (.of ℂ) ⟶ B.toScheme, t ≫ B.ι = w ≫ L.ι := by
  let D := g.appTop yCoord+f.appTop yCoord
  obtain ⟨B,p,hp,mem,unit⟩ := actualUUVBasic L D
  have H := congrArg p.appTop ef
  have J := congrArg p.appTop eg
  simp only [map_pow,map_add,map_mul] at H J
  unfold D at unit
  rw [map_add] at unit
  obtain ⟨z,ht,hc⟩ := actualUUUTangentIdentity _ _ _ _ _ _ H J unit
  have h₁ : (p ≫ f) ≫ U.ι = B.ι ≫ pullback.fst σ σ := by
    rw [Category.assoc,hf,← Category.assoc,hp]
  have h₂ : (p ≫ g) ≫ U.ι = B.ι ≫ pullback.snd σ σ := by
    rw [Category.assoc,hg,← Category.assoc,hp]
  refine ⟨B,p,⟨.inl (p ≫ f),.inl (p ≫ g),by rw [foot,Category.comp_id,h₁],
    by rw [foot,Category.comp_id,h₂],z⟩,hp,rfl,rfl,hc,ht,?_⟩
  intro w ne
  have nz : picGeoComplexRing (w.appTop D) ≠ 0 := by
    unfold D
    rw [map_add,map_add]
    exact ne
  have hu : IsUnit (w.appTop D) := by
    rw [← picGeoComplexRing.symm_apply_apply (w.appTop D)]
    exact
      (isUnit_iff_ne_zero.mpr nz).map picGeoComplexRing.symm.toRingHom
  have incl : Set.range (w ≫ L.ι) ⊆ Set.range B.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z,rfl⟩
    apply mem (w z)
    change z ∈ w ⁻¹ᵁ L.toScheme.basicOpen D
    rw [Scheme.preimage_basicOpen_top]
    apply ((Spec (.of ℂ)).mem_basicOpen (w.appTop D) z (by trivial)).mpr
    exact hu.map ((Spec (.of ℂ)).presheaf.germ ⊤ z (by trivial)).hom
  exact ⟨_,IsOpenImmersion.lift_fac B.ι (w ≫ L.ι) incl⟩

#print axioms actualUUUTangentOpen
#print axioms actualUUUTangentDiagonal
end Q484.HeightFull


