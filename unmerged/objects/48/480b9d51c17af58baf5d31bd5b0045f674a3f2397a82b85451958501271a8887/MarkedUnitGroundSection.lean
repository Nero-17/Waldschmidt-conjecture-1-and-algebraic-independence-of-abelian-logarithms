import Q484.HeightFull.MarkedUnitExtendSection
import Q484.HeightFull.MarkedUnitOpenComparison
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 1800000
variable {K : Type} [Field K]
    {B T U : Over (Spec (CommRingCat.of K))} [GrpObj B] [GrpObj T]
    [IsCommMonObj B] [IsCommMonObj T]

local notation "H" => schemePoints B (Over.mk (𝟙 (Spec (CommRingCat.of K))))
local notation "V" => schemePoints T (Over.mk (𝟙 (Spec (CommRingCat.of K))))

open Q484.Height
theorem markedGroundSection [Infinite H] {A : Type} [AddCommGroup A]
    (D : SigmaExtension A K) (φ : H →+ A) (p : V →+ H) (κ : p.ker ≃+ Additive Kˣ)
    (mark : H) (incl : U ⟶ B) (s : U ⟶ T)
    (S : H → V) (hs : ∀ a, p (S a) = a)
    (chart : ∀ b, b ≠ 0 → b ≠ mark → b ≠ -mark →
      ∃ v : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ U, v ≫ incl = b.toMul ∧ v ≫ s = (S b).toMul)
    (law : ∀ a b, a ∉ ({0,mark,-mark} : Set H) → b ∉ ({0,mark,-mark} : Set H) →
      a+b ∉ ({0,mark,-mark} : Set H) →
      κ ⟨S a + S b - S (a+b), by change p _ = 0; rw [map_sub,map_add,hs,hs,hs,sub_self]⟩ =
        D.μ (φ a) (φ b) (φ mark)) :
    ∃ (secK : H → V) (hsK : ∀ a, p (secK a) = a),
      (∀ b, b ≠ 0 → b ≠ mark → b ≠ -mark →
        ∃ v : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ U, v ≫ incl = b.toMul ∧ v ≫ s = (secK b).toMul) ∧
      ∀ a b, κ ⟨secK a + secK b - secK (a+b), by
        change p _ = 0; rw [map_sub,map_add,hsK,hsK,hsK,sub_self]⟩ = D.μ (φ a) (φ b) (φ mark) := by
  let bad : Set H := {0,mark,-mark}
  have finite : bad.Finite := by simp [bad]
  have surj : Function.Surjective p := fun a => ⟨S a,hs a⟩
  have defect (a b : H) (ha : a ∉ bad) (hb : b ∉ bad) (hab : a+b ∉ bad) :
      S a + S b - S (a+b) = (κ.symm (D.μ (φ a) (φ b) (φ mark))).val := by
    rw [← law a b ha hb hab,κ.symm_apply_apply]
  obtain ⟨ψ,good⟩ := MarkedUnit.openHomExtend p surj bad finite (D.openLift (φ mark) p κ S hs φ)
    (fun x y hx hy hz => D.openLift_add (φ mark) p κ S hs φ (fun a => a ∉ bad) defect x y hx hy
      (by rw [map_add] at hz; exact hz))
  obtain ⟨pr,ker,sec⟩ := D.openLiftFull (φ mark) p κ S hs φ bad finite ψ good
  obtain ⟨secK,hsK,hμ,_,unique⟩ := D.extendSection (φ mark) p κ φ ψ pr ker surj
  refine ⟨secK,hsK,?_,hμ⟩
  intro b h₀ h₁ h₂
  rw [unique b (S b) (hs b) (sec b (by simp [bad,h₀,h₁,h₂]))]
  exact chart b h₀ h₁ h₂
#print axioms markedGroundSection
end Q484.HeightFull

