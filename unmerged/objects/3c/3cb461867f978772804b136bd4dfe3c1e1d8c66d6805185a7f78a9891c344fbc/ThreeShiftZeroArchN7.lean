import Q484.MixedSlots.ThreeShiftFixedArchLiftN7
namespace Q484.MixedSlots
open Q484.Height Q484.JointCrystal Q484.Crystal.NeroFirstCopy Q484.ChartPhysical Q484.Crystal
open NumberField
open scoped PeriodPair Classical
attribute [local instance] jetAdditive

theorem threeShiftOriginMissN7 {I G : Type} [Fintype G]
    {A E : I → Type} [∀ i, AddCommGroup (A i)] [∀ i, AddCommGroup (E i)]
    (D : ∀ i, Finset (A i)) (origin : ∀ i, 0 ∈ D i)
    (place : ∀ i, A i →+ E i) (q : ∀ i, ℂ →+ E i)
    (read : ∀ i, G → E i) (hit : ∀ l : threeShiftPoleLabelsN7 D, E l.1 → Prop)
    (N : ℕ) (δ : ℝ) (hd : 0 < δ)
    (hh : ∀ l y, hit l y ↔ ∃ u : ℂ, q l.1 u = y - (place l.1 l.2.val - 0) ∧
      ‖u‖ ≤ δ / (3 * N)) (g : G)
    (hg : g ∉ (Finset.univ.filter fun x => ∃ l, hit l (read l.1 x))) :
    ∀ i, read i g ≠ 0 := by
  intro i hz
  apply hg
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨i,0,origin i⟩,?_⟩
  apply (hh ⟨i,0,origin i⟩ _).mpr
  refine ⟨0,?_,by rw [norm_zero]; positivity⟩
  change q i 0 = read i g - (place i 0 - 0)
  simp only [hz,map_zero,sub_zero]

theorem threeShiftZeroLabelsN7 {B : Type} {A : B ⊕ Fin 2 → Type} [∀ i, Zero (A i)]
    (i : B ⊕ Fin 2) :
    (0 : A i) ∈ threeShiftFixedPolesN7 (A := A) (fun _ => {0}) i := by
  cases i <;> exact Finset.mem_singleton_self _

noncomputable def threeShiftZeroArchN7 {B V W T : Type} [Fintype B] [Fintype W]
    {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [DecidableEq Ω] [Algebra Ω ℂ]
    {curve : (B ⊕ Fin 2) → WeierstrassCurve.Affine K} (β : ∀ i, CurveBetti (curve i) Ω)
    {E : V ⊕ W → (B ⊕ Fin 2) → Type} [∀ v i, AddCommGroup (E v i)]
    (place : ∀ v i, WeierstrassCurve.Affine.Point ((curve i).baseChange Ω) →+ E v i)
    (hp : ∀ v i, Function.Injective (place v i))
    {M : V → Type} [∀ v, NormedField (M v)] [∀ v, IsUltrametricDist (M v)]
    [∀ v, CharZero (M v)] [∀ v, DecidableEq (M v)]
    (model : ∀ v, (B ⊕ Fin 2) → WeierstrassCurve.Affine (M v))
    (j : ∀ v l, E (.inl v) l →+ (model v l).Point)
    (hj : ∀ v l, Function.Injective (j v l))
    (integral : ∀ v l, ‖(model v l).a₁‖ ≤ 1 ∧ ‖(model v l).a₂‖ ≤ 1 ∧ ‖(model v l).a₃‖ ≤ 1 ∧
      ‖(model v l).a₄‖ ≤ 1 ∧ ‖(model v l).a₆‖ ≤ 1)
    (period : W → (B ⊕ Fin 2) → PeriodPair) (q : ∀ w : W, ∀ i, ℂ →+ E (.inr w) i)
    (Λ : W → (B ⊕ Fin 2) → ℤ × ℤ →+ ℂ)
    (disc : ∀ w i, DiscreteTopology (q w i).ker)
    (surj : ∀ w i, Function.Surjective (q w i))
    (exactness : ∀ w i z, q w i z = 0 ↔ z ∈ Set.range (Λ w i))
    (range_eq : ∀ w i, Set.range (Λ w i) = ((period w i).lattice : Set ℂ))
    (η : ∀ w i, (period w i).lattice.toAddSubgroup →+ ℂ)
    (shift : ∀ w i, ∀ t ∉ (period w i).lattice, ∀ p : (period w i).lattice.toAddSubgroup,
      tracePeriodZeta (period w i) (t + p.val) = tracePeriodZeta (period w i) t + η w i p)
    (mark : T) :=
  threeShiftFixedArchLiftN7 (B := B) (V := V) (W := W) (T := T) (K := K) (Ω := Ω)
    (curve := curve) (E := E) (M := M) β (fun _ => {0}) (fun _ => Finset.mem_singleton_self _)
    place hp (fun _ _ => 0) model j hj integral period q Λ disc surj exactness range_eq η shift
    mark (fun _ _ _ => 0) (fun _ _ _ => 0)
    (fun w i => (map_zero (q w (.inl i))).symm) (fun _ _ => rfl)

theorem threeShiftZeroBareN7 {B G : Type} [Fintype G]
    {A E : B ⊕ Fin 2 → Type} [∀ i, AddCommGroup (A i)] [∀ i, AddCommGroup (E i)]
    (place : ∀ i, A i →+ E i) (q : ∀ i, ℂ →+ E i)
    (read : ∀ i, G → E i) (N : ℕ) (δ : ℝ) (hd : 0 < δ) :
    let D := threeShiftFixedPolesN7 (A := A) (fun _ => {0})
    ∀ hit : ∀ l : threeShiftPoleLabelsN7 D, E l.1 → Prop,
    (∀ l y, hit l y ↔ ∃ u : ℂ, q l.1 u = y - (place l.1 l.2.val - 0) ∧
      ‖u‖ ≤ δ / (3 * N)) → ∀ g : G,
    g ∉ (Finset.univ.filter fun x => ∃ l, hit l (read l.1 x)) → ∀ i, read i g ≠ 0 := by
  intro D hit hh g hg
  exact threeShiftOriginMissN7 D (threeShiftZeroLabelsN7 (A := A)) place q read hit N δ hd hh g hg

#print axioms threeShiftOriginMissN7
#print axioms threeShiftZeroBareN7
#print axioms threeShiftZeroArchN7
end Q484.MixedSlots
