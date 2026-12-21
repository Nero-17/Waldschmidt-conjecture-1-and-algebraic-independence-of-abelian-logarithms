import JCMReference
import JCMFiber
namespace Q484.JointCrystal
open Q484.Geometry Q484.Height WeierstrassCurve.Affine Filter Q484.Rank
noncomputable section

variable {I K L : Type} [Fintype I] [DecidableEq I] [Field K] [Field L] [Algebra K L]
  [DecidableEq K] [DecidableEq L] (W : WeierstrassCurve.Affine K)
local notation "El" => Point (W.baseChange L)

open scoped CategoryTheory.MonObj
theorem cm_unique_analytic_first_from_reference [IsAlgClosed L] {A : AbelianVariety K}
    (milne : A.MilneFiniteFlat) (b : A.pointsOver L ≃+ El) (n₀ : ℕ) (hn : 0 < n₀) (P : I → W.Point)
    {F : Nat.Primes → Type*} [∀ l, AddCommGroup (F l)]
    {T : Nat.Primes → Type*} [∀ l, Finite (T l)]
    (j : ∀ l, El →+ F l) (inj : ∀ l, Function.Injective (j l))
    (left : ∀ l : Nat.Primes, {z : El // l.val • z = 0} ≃ T l)
    (right : ∀ l : Nat.Primes, {z : F l // l.val • z = 0} ≃ T l)
    (analytic : ∀ l, I → F l)
    (division : ∀ (l : Nat.Primes) i, l.val • analytic l i =
      j l (weierstrassBasePoint W L (P i)))
    (H : AddSubgroup (I → El))
    {C : Type*} [Field C] [CharZero C]
    {R : Type*} [CommRing R]
    (ρ : R →+* AddMonoid.End El)
    (e : TensorProduct ℤ ℚ R ≃+* C)
    (indep : letI := cmActualPointModule ρ
             letI := cmPointAction El e
             LinearIndependent C (fun i => rationalTensor El
               (weierstrassBasePoint W L (P i))))
    (multiple : ∃ m : ℕ, 0 < m ∧ m • (fun i => weierstrassBasePoint W L (P i)) ∈ H)
    (complement : H ≠ ⊤ → ∃ (D : AddSubgroup (I → El)) (n : ℕ)
      (u : (I → El) →+ (H × D)), 0 < n ∧
      (∀ (a : H) (b : D), u ((a : I → El) + (b : I → El)) = n • (a,b)) ∧
      ∀ i j : I, ∃ r : R, ∀ z : El, (((detectorProjection i).comp H.subtype).comp
        ((AddMonoidHom.fst H D).comp u)) (Pi.single j z) = ρ r z)
    (q : Nat.Primes → ℕ → I → El)
    (hq : ∀ l i, l.val • q l 0 i = weierstrassBasePoint W L (P i))
    (qs : ∀ l n i, l.val • q l (n+1) i = q l n i)
    (relative : letI : TopologicalSpace El := ⊥
                ∃ V : Set (adelicTate I El), IsOpen V ∧
                  ((adelicKummerMap W L P q hq qs).range : Set (adelicTate I El)) =
                    V ∩ {x | ∀ l n, x.val l n ∈ H}) :
    ∃! first : Nat.Primes → I → El,
      (∀ l i, j l (first l i) = analytic l i) ∧
      ∃ chosen : ∀ (l : Nat.Primes) i, l.val • first l i = weierstrassBasePoint W L (P i),
    ∀ᶠ l : Nat.Primes in Filter.cofinite,
      ∀ basis : killedBy l.val El ≃+ (ZMod l.val × ZMod l.val),
      Function.Surjective (fun σ =>
        n₀ • (weierstrassKummer W L l.val basis P (first l) (chosen l) σ)) := by
  have lift : ∀ (l : Nat.Primes) (i : I), ∃ z : El,
      l.val • z = weierstrassBasePoint W L (P i) ∧ j l z = analytic l i := by
    intro l i
    exact (cm_fiber_of_equal_labels (j l) (inj l) l.val (left l) (right l)
      (cm_div_actual milne b l.val l.property.pos)
      (weierstrassBasePoint W L (P i)) (analytic l i) (division l i)).exists
  choose first chosen image using lift
  refine ⟨first, ⟨image, chosen, ?_⟩, ?_⟩
  · exact cm_scaled_marking_from_reference W milne b n₀ hn P first chosen H ρ e
      indep multiple complement q hq qs relative
  · intro other h
    funext l i
    exact inj l ((h.1 l i).trans (image l i).symm)

end
end Q484.JointCrystal
