import Q484.HeightComplex.MarkedGroundOpen
import Q484.HeightFull.MarkedSectionFamilyDescent
import Q484.HeightFull.MarkedUnitOrbitNatural
import Q484.HeightFull.SigmaExtension
namespace Q484.Height
open CategoryTheory AlgebraicGeometry Q484.Geometry IntegralTorus Q484.HeightFull
open scoped CategoryTheory.MonObj Classical
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
variable {K : Type} [Field K] {B T U : Over (Spec (.of K))} [GrpObj B] [IsCommMonObj B]
    [GrpObj T] [IsCommMonObj T]
local notation "O" => Over.mk (𝟙 (Spec (CommRingCat.of K)))
local notation "V" => Over.mk (fieldSpecMap K K)
local notation "jK" => restrictPoints B (fieldPointArrow K K)

theorem markedSelfDescent [Infinite (schemePoints B O)]
    (π : T ⟶ B) [IsMonHom π] (incl : U ⟶ B) [Mono incl] [IsOpenImmersion incl.left]
    (sec : U ⟶ T) (hsec : sec ≫ π = incl)
    (κK : (markedGroundMap π).ker ≃+ Additive Kˣ)
    (p : schemePoints T V →+ schemePoints B V) (κ : p.ker ≃+ Additive Kˣ)
    (inc : schemeTorus K Unit ⟶ T)
    (hiK : ∀ a, (κK.symm a).val.toMul = unitSections K Unit (fun _ => a) ≫ inc)
    (hi : ∀ a, (κ.symm a).val.toMul = unitPoint K K Unit (fun _ => a) ≫ inc)
    {A : Type} [AddCommGroup A] (D : SigmaExtension A K)
    (φK : schemePoints B O →+ A) (φ : schemePoints B V →+ A) (comm : ∀ a, φ (jK a) = φK a)
    (P : schemePoints B O) (s : schemePoints B V → schemePoints T V) (hs : ∀ a, p (s a) = a)
    (hμ : ∀ a b, κ ⟨s a + s b - s (a+b), by
      change p _ = 0; rw [map_sub,map_add,hs,hs,hs,sub_self]⟩ = D.μ (φ a) (φ b) (φK P))
    (chart : ∀ b, b ≠ 0 → b ≠ jK P → b ≠ -jK P →
      ∃ u : V ⟶ U, u ≫ incl = b.toMul ∧ u ≫ sec = (s b).toMul) :
    ∃ (t : schemePoints B O → schemePoints T O) (ht : ∀ a, markedGroundMap π (t a) = a),
      (∀ b, b ≠ 0 → b ≠ P → b ≠ -P → ∃ u : O ⟶ U, u ≫ incl = b.toMul ∧ u ≫ sec = (t b).toMul) ∧
      ∀ a b, κK ⟨t a + t b - t (a+b), by
        change markedGroundMap π _ = 0; rw [map_sub,map_add,ht,ht,ht,sub_self]⟩ = D.μ (φK a) (φK b) (φK P) := by
  obtain ⟨s₀,hs₀,chart₀⟩ := markedGroundOpen (I := Unit) (J := fun _ => Unit) (T := fun _ _ => T)
    (F := K) (fun _ _ => P) (fun _ _ => s) (fun _ _ => U) (fun _ _ => incl) (fun _ _ => sec)
    (fun _ _ => chart) (fun _ _ => π) (fun _ _ => hsec)
  have compat (a b : schemePoints B O) :
      Additive.ofMul (Units.map (algebraMap K K).toMonoidHom (D.μ (φK a) (φK b) (φK P)).toMul) =
      D.μ (φ (jK a)) (φ (jK b)) (φK P) := by
    rw [comm,comm]
    apply Additive.toMul.injective
    apply Units.ext
    rfl
  obtain ⟨t,ht,hc,_,hm⟩ := markedSectionFamilyDescent (I := Unit) (J := fun _ => Unit)
    (T := fun _ _ => T) (F := K) (fun _ _ => P) s₀ (fun _ _ => s) (fun _ _ => U) (fun _ _ => incl)
    (fun _ _ => sec) chart₀ (fun _ _ => chart) (fun _ _ => markedGroundMap π) (fun _ _ => κK)
    (fun _ _ => p) (fun _ _ => κ) (fun _ _ => inc) (fun _ _ => hiK) (fun _ _ => hi)
    hs₀ (fun _ _ => hs) (fun _ _ a b => D.μ (φK a) (φK b) (φK P))
    (fun _ _ a b => D.μ (φ a) (φ b) (φK P)) (fun _ _ => hμ) (fun _ _ => compat)
  exact ⟨t () (),ht () (),hc () (),hm () ()⟩
#print axioms markedSelfDescent
end Q484.Height
