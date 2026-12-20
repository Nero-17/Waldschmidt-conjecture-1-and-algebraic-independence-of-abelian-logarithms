import Q484.HeightFull.OpenImagePure
import Q484.HeightFull.TowerDivision

namespace Q484.Height
open Q484.JointCrystal WeierstrassCurve.Affine
attribute [local instance] primeFact weierstrassAction
variable {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L]
  [Algebra L ℂ] [IsAlgClosed L] (W : WeierstrassCurve.Affine K)
  (exp : ℂ →+ Point ((W.baseChange L).baseChange ℂ)) (Λ : ℤ × ℤ →+ ℂ)
  (hexp : Function.Surjective exp) (hinj : Function.Injective Λ)
  (exactness : ∀ v, exp v = 0 ↔ ∃ z, Λ z = v)

noncomputable def actionPureBetti : CurveBetti W L :=
  ⟨exp,Λ,hexp,hinj,exactness,torsionCountOfPeriods W exp Λ hexp hinj exactness⟩

local notation "D" => actionPureBetti W exp Λ hexp hinj exactness

theorem actionPureOpen [Algebra.IsAlgebraic K L] [IsGalois K L]
    (index : (D).tate.range.FiniteIndex) : IsOpen (Set.range (D).tate) :=
  curveBetti_open_of_index D index

/-- A representation specified by its action on the actual period fractions
at all prime powers agrees with the constructed adelic representation. -/
theorem actionPureUnique
    (ρ : (L ≃ₐ[K] L) →* (∀ p : Nat.Primes, (Mat2 ℤ_[p.val])ˣ))
    (comparison : ∀ (g : L ≃ₐ[K] L) (p : Nat.Primes) (n : ℕ),
      (PadicInt.toZModPow n).mapMatrix (ρ g p).val =
        pureBlock (p.val^n) ((D).basis _ (pow_ne_zero n p.property.ne_zero)) g 1) :
    ρ = (D).tate := by
  apply MonoidHom.ext
  intro g
  funext p
  apply Units.ext
  apply Matrix.ext
  intro i j
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  exact congrArg (fun M : Mat2 (ZMod (p.val^n)) => M i j)
    ((comparison g p n).trans ((D).tateSpec g p n).symm)

end Q484.Height

