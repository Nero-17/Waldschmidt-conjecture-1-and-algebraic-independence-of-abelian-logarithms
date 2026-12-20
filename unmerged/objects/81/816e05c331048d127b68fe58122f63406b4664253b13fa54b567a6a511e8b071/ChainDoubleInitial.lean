import Q484.HeightFull.FixedMarkedCentral
import Q484.HeightFull.MarkedUnitSectionBaseChange
import Q484.HeightFull.MarkedUnitSectionLift
import Q484.SingleCrystal.ChainDoubleRoots
namespace Q484.JointCrystal
open Q484.Height Q484.Height.ComplexFactor Q484.Height.MarkedProjection Q484.Crystal Q484.Height.MarkedUnit
open scoped Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
variable {I E H A K L C : Type} [LinearOrder I] [AddCommGroup E] [AddCommGroup H]
    [AddCommGroup A] [Field K] [Field L] [Algebra K L] [Algebra K ℂ] [Algebra L ℂ]
    [IsScalarTower K L ℂ] [AddCommGroup C]
    {ι : A →+ C} {u : ℂ →+ C} {Λ η : ℤ × ℤ →+ ℂ}

theorem chainDoubleInitial
    (chart : EllipticChart (Labels (upperMarks (I := I))))
    (h : SigmaPeriods chart.S Λ η) (z t : I → ℂ)
    (units : ∀ i : I, upperMarks i → Kˣ) :
    ∃ γ : PairIndex I → ℂ,
    ∀ (L : Type) [Field L] [Algebra K L] [Algebra L ℂ] [IsScalarTower K L ℂ]
      (A C : Type) [AddCommGroup A] [AddCommGroup C]
      (D : SigmaExtension A L) (ι : A →+ C) (u : ℂ →+ C)
      (log : A → ℂ) (law : ∀ a, u (log a) = ι a)
      (realize : ∀ a b c, algebraMap L ℂ ((D.μ a b c).toMul : L) =
        sigmaMultiply chart.S (log a) (log b) (log c))
      (exactness : ∀ x, u x = 0 ↔ ∃ a, Λ a = x)
      (i : I) (j : upperMarks i) (b : A) (y : D.Point b),
    y.value.toMul = Units.map (algebraMap K L).toMonoidHom (units i j) →
    (D.coordinates ι u chart.S log law realize h exactness).value b y (z i) (chart.q (.inl i) j) =
      Complex.exp (centerExtend γ (.inl i) j - t i * chart.q (.inl i) j) := by
  obtain ⟨γ,hγ⟩ := fixedMarkedCentral (algebraMap K ℂ) units chart h z t
  refine ⟨γ,?_⟩
  intro L _ _ _ _ A C _ _ D ι u log law realize exactness i j b y hy
  change algebraMap L ℂ (y.value.toMul : L) * sigmaInverse chart.S (z i) (chart.q (.inl i) j) = _
  rw [hy]
  change algebraMap L ℂ (algebraMap K L (units i j : K)) * _ = _
  rw [← IsScalarTower.algebraMap_apply K L ℂ]
  exact hγ i j

theorem chainDoubleLift {T T₀ H₀ : Type} [AddCommGroup T] [AddCommGroup T₀] [AddCommGroup H₀]
    (D : SigmaExtension A L) (φ : H →+ A) (q : A)
    (pr : T →+ H) (κ : pr.ker ≃+ Additive Lˣ) (s : H → T) (hs : ∀ x, pr (s x) = x)
    (μ : ∀ a b, κ ⟨s a + s b - s (a+b), by
      change pr _ = 0
      rw [map_sub,map_add,hs,hs,hs,sub_self]⟩ = D.μ (φ a) (φ b) q)
    (π : E →+ H) (lift : E →+ T) (hl : ∀ x, pr (lift x) = π x)
    (pr₀ : T₀ →+ H₀) (κ₀ : pr₀.ker ≃+ Additive Kˣ) (s₀ : H₀ → T₀) (hs₀ : ∀ x, pr₀ (s₀ x) = x)
    (e : H₀ →+ H) (a : T₀ →+ T) (x₀ : T₀) (P : E)
    (hx : a x₀ = lift P) (hp : e (pr₀ x₀) = pr (a x₀))
    (hk : ∀ x : Kˣ, a (κ₀.symm (Additive.ofMul x)).val =
      (κ.symm (Additive.ofMul (Units.map (algebraMap K L).toMonoidHom x))).val)
    (hc : a (s₀ (pr₀ x₀)) = s (e (pr₀ x₀))) :
    let ψ := (D.sectionLift q pr κ s hs φ μ).comp lift
    (∀ x, D.model.π q (ψ x) = φ (π x)) ∧
    (∀ x, (ψ x).value.toMul = markedCoordinate pr κ s hs (lift x)) ∧
    (ψ P).value.toMul = Units.map (algebraMap K L).toMonoidHom (markedCoordinate pr₀ κ₀ s₀ hs₀ x₀) := by
  intro ψ
  refine ⟨fun x => congrArg φ (hl x),fun _ => rfl,?_⟩
  change markedCoordinate pr κ s hs (lift P) = _
  rw [← hx]
  exact markedCoordinate_baseChange pr₀ κ₀ s₀ hs₀ pr κ s hs (algebraMap K L) e a hk x₀ hp hc

#print axioms chainDoubleInitial
#print axioms chainDoubleLift
end Q484.JointCrystal

