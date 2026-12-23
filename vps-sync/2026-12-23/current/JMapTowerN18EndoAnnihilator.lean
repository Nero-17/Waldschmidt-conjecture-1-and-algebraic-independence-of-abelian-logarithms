import Q484.Height.CMIndependence
namespace Q484.Height
variable {I E X : Type} [Fintype I] [DecidableEq I] [AddCommGroup E] [TopologicalSpace X]

/-- Conditional geometric inputs: finite components of the orbit closure,
a scaled retraction onto its identity component, divisibility and the
integral basis expansion of geometric coordinate maps. -/
theorem n18_endo_annihilator (P : I → E) (point : (I → E) → X) (θ : E →+ E)
    (components : ∀ Z : Set X, IsClosed Z → Z ≠ Set.univ →
      (∀ k : ℤ, point (k • P) ∈ Z) →
      ∃ (H : AddSubgroup (I → E)) (n : ℕ) (label : ℤ → Fin n),
        H ≠ ⊤ ∧ (∀ j k, label j = label k → j • P - k • P ∈ H) ∧
        ∃ (R : (I → E) →+ (I → E)) (d : ℤ), d ≠ 0 ∧
          (∀ x, R x ∈ H) ∧ (∀ x ∈ H, R x = d • x) ∧
          ∀ i j : I, ∃ a b : ℤ, ∀ y : E,
            R (Pi.single j y) i = a • y + b • θ y)
    (divisible : ∀ d : ℤ, d ≠ 0 → Function.Surjective (fun x : I → E => d • x)) :
    ∀ Z : Set X, IsClosed Z → Z ≠ Set.univ →
      (∀ k : ℤ, point (k • P) ∈ Z) →
      ∃ (a b : I → ℤ) (m : ℤ), m ≠ 0 ∧ (θ = 0 → b = 0) ∧
        (a ≠ 0 ∨ b ≠ 0) ∧ m • (∑ i, (a i • P i + b i • θ (P i))) = 0 := by
  classical
  intro Z hc hp horbit
  obtain ⟨H,n,label,hproper,hlabel,R,d,hd,hrange,hfix,hbasis⟩ :=
    components Z hc hp horbit
  have collision : ¬ Function.Injective label := fun h => (Finite.of_injective label h).false
  unfold Function.Injective at collision
  push Not at collision
  obtain ⟨j,k,he,hne⟩ := collision
  have hm : (j - k) • P ∈ H := by
    rw [sub_smul]
    exact hlabel j k he
  have different : ∃ x : I → E, ∃ i, R x i ≠ d • x i := by
    by_contra! hall
    apply hproper
    apply top_unique
    intro y _
    obtain ⟨x,rfl⟩ := divisible d hd y
    have e : R x = d • x := funext (hall x)
    change d • x ∈ H
    rw [← e]
    exact hrange x
  obtain ⟨x,i,hx⟩ := different
  choose u v huv using hbasis i
  let a : I → ℤ := fun l => u l - if l = i then d else 0
  let b : I → ℤ := fun l => if θ = 0 then 0 else v l
  have expand (y : I → E) :
      (∑ l, (a l • y l + b l • θ (y l))) = R y i - d • y i := by
    have split : (∑ l, Pi.single l (y l) : I → E) = y := by
      funext p
      simp [Finset.sum_apply, Pi.single_apply]
    have row : (∑ l, R (Pi.single l (y l)) i) = R y i := by
      simpa only [map_sum, Finset.sum_apply] using congrArg (fun z => R z i) split
    rw [← row]
    calc
      _ = ∑ l, (R (Pi.single l (y l)) i - (if l = i then d else (0 : ℤ)) • y l) := by
        apply Finset.sum_congr rfl
        intro l _
        rw [huv l]
        by_cases hθ : θ = 0
        · simp [a,b,hθ,sub_smul]
        · simp only [a,b,if_neg hθ,sub_smul]
          abel
      _ = _ := by rw [Finset.sum_sub_distrib]; simp [ite_smul]
  refine ⟨a,b,j-k,sub_ne_zero.mpr hne,fun h => by ext l; simp [b,h],?_,?_⟩
  · by_contra! hz
    apply hx
    apply sub_eq_zero.mp
    rw [← expand]
    simp [hz.1,hz.2]
  · have e := congrFun (hfix _ hm) i
    rw [map_zsmul] at e
    change (j-k) • R P i = d • ((j-k) • P i) at e
    rw [expand,smul_sub,e,smul_comm (j-k) d,sub_self]
end Q484.Height
