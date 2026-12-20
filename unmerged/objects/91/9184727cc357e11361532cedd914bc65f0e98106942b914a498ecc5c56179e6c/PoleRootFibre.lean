import Q484.HeightFull.MarkedUnitSectionLift
import Q484.HeightFull.MarkedProjectionData
import Q484.HeightFull.SigmaExtensionPower

namespace Q484.Height.SigmaExtension

variable {B F T H : Type} [AddCommGroup B] [Field F] [AddCommGroup T] [AddCommGroup H]
    (D : SigmaExtension B F) (q : B) (p : T →+ H) (κ : p.ker ≃+ Additive Fˣ)
    (s : H → T) (hs : ∀ a, p (s a) = a) (φ : H →+ B)
    (hμ : ∀ a b, κ ⟨s a + s b - s (a+b), by
      change p _ = 0
      rw [map_sub,map_add,hs,hs,hs,sub_self]⟩ = D.μ (φ a) (φ b) q)

include hμ in
theorem sectionLift_fibre (a : H) (b : D.Point q) (hb : b.base = φ a) :
    ∃! y, p y = a ∧ D.sectionLift q p κ s hs φ hμ y = b := by
  let k := κ.symm b.value
  have hk : p k.val = 0 := k.property
  have he : p (k.val + s a) = a := by rw [map_add,hk,hs,zero_add]
  refine ⟨k.val + s a,⟨he,?_⟩,?_⟩
  · apply Point.ext
    · rw [sectionLift_base,he,hb]
    · rw [sectionLift_value,← κ.apply_symm_apply b.value]
      apply congrArg κ
      apply Subtype.ext
      change k.val + s a - s (p (k.val+s a)) = k.val
      rw [he,add_sub_cancel_right]
  · rintro y ⟨hy,hy'⟩
    have h := congrArg Point.value hy'
    rw [sectionLift_value] at h
    have eq := congrArg Subtype.val (κ.injective (h.trans (κ.apply_symm_apply _).symm))
    change y - s (p y) = k.val at eq
    rw [hy] at eq
    exact sub_eq_iff_eq_add.mp eq
end Q484.Height.SigmaExtension
namespace Q484.Height.MarkedProjectionData
open CategoryTheory AlgebraicGeometry Q484.Geometry MarkedProjection
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
variable {K L I : Type} [Field K] [Field L] [Algebra K L] {J : I → Type}
    {G₀ B₀ : Over (Spec (.of K))} [GrpObj G₀] [IsCommMonObj G₀] [GrpObj B₀] [IsCommMonObj B₀]
local notation "Src" => schemePoints G₀ (Over.mk (fieldSpecMap K L))
local notation "Tgt" => schemePoints B₀ (Over.mk (fieldSpecMap K L))
theorem hpRootFibre (datum : MarkedProjectionData G₀ B₀ L J) (N : ℕ)
    {T₀ : ∀ i, J i → Over (Spec (CommRingCat.of K))} [∀ i j, GrpObj (T₀ i j)] [∀ i j, IsCommMonObj (T₀ i j)]
    (πT : ∀ i j, schemePoints (T₀ i j) (Over.mk (fieldSpecMap K L)) →+ Tgt)
    (κ : ∀ i j, (πT i j).ker ≃+ Additive Lˣ)
    (lT : ∀ i j, G₀ ⟶ T₀ i j) [∀ i j, IsMonHom (lT i j)]
    (proj : ∀ i j z, πT i j (mapFieldPoints (lT i j) z) = datum.base z i)
    (S : ∀ i j, Tgt → schemePoints (T₀ i j) (Over.mk (fieldSpecMap K L)))
    (hsT : ∀ i j b, πT i j (S i j b) = b)
    (ker : ∀ x, (∀ i, datum.base x i = 0) → (∀ i j, mapFieldPoints (lT i j) x = 0) →
      ∃! y, (∀ i, datum.base y i = 0) ∧ (∀ i j, mapFieldPoints (lT i j) y = 0) ∧ N • y = x)
    (sur : ∀ (a : I → Tgt) (b : ∀ i j, schemePoints (T₀ i j) (Over.mk (fieldSpecMap K L))),
      (∀ i j, πT i j (b i j) = a i) →
      ∃ x, (∀ i, datum.base x i = a i) ∧ ∀ i j, mapFieldPoints (lT i j) x = b i j)
    {A : Type} [AddCommGroup A] (φ : Tgt →+ A) (D : SigmaExtension A L)
    (hμ : ∀ i j a b, κ i j ⟨S i j a + S i j b - S i j (a+b), by
      change πT i j _ = 0
      rw [map_sub,map_add,hsT,hsT,hsT,sub_self]⟩ = D.μ (φ a) (φ b) (φ (datum.marks i j))) :
    let ψ := fun i j => D.sectionLift (φ (datum.marks i j)) (πT i j) (κ i j) (S i j) (hsT i j) φ (hμ i j)
    let liftT := fun i j => (ψ i j).comp (mapFieldPoints (lT i j))
    (∀ x, (∀ i, datum.base x i = 0) → (∀ i j, liftT i j x = 0) →
      ∃! y, (∀ i, datum.base y i = 0) ∧ (∀ i j, liftT i j y = 0) ∧ N • y = x) ∧
    (∀ (a : I → Tgt) (b : ∀ i j, D.Point (φ (datum.marks i j))),
      (∀ i j, D.model.π (φ (datum.marks i j)) (b i j) = φ (a i)) →
      ∃ x, (∀ i, datum.base x i = a i) ∧ ∀ i j, liftT i j x = b i j) := by
  intro ψ liftT
  have eq (x : Src) (hx : ∀ i, datum.base x i = 0) :
      (∀ i j, liftT i j x = 0) ↔ ∀ i j, mapFieldPoints (lT i j) x = 0 := by
    constructor
    · intro h i j
      have hu := D.sectionLift_fibre (φ (datum.marks i j)) (πT i j) (κ i j) (S i j) (hsT i j)
        φ (hμ i j) 0 0 (by rw [map_zero]; rfl)
      exact hu.unique ⟨(proj i j x).trans (hx i),h i j⟩ ⟨map_zero _,map_zero _⟩
    · intro h i j
      exact (congrArg (ψ i j) (h i j)).trans (map_zero _)
  constructor
  · intro x hx ht
    obtain ⟨y,⟨hy,hy',hn⟩,hu⟩ := ker x hx ((eq x hx).mp ht)
    exact ⟨y,⟨hy,(eq y hy).mpr hy',hn⟩,fun z hz => hu z ⟨hz.1,(eq z hz.1).mp hz.2.1,hz.2.2⟩⟩
  · intro a b hb
    choose c hc using fun i j => (D.sectionLift_fibre (φ (datum.marks i j)) (πT i j) (κ i j)
      (S i j) (hsT i j) φ (hμ i j) (a i) (b i j) (hb i j)).exists
    obtain ⟨x,hx,hy⟩ := sur a c (fun i j => (hc i j).1)
    exact ⟨x,hx,fun i j => (congrArg (ψ i j) (hy i j)).trans (hc i j).2⟩
#print axioms hpRootFibre
end Q484.Height.MarkedProjectionData
