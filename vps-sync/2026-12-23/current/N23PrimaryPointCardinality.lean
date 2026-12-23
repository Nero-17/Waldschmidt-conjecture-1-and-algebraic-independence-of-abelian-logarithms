import N23DualPrimaryKernel

namespace Q484

variable {G : Type*} [AddCommGroup G]

private theorem n23DoubleBound
    (unique : ∀ x y : G, x ≠ 0 → y ≠ 0 → (2:ℕ) • x = 0 → (2:ℕ) • y = 0 → x = y)
    (n : ℕ) :
    Finite {x : G // (2^n : ℕ) • x = 0} ∧
    Nat.card {x : G // (2^n : ℕ) • x = 0} ≤ 2^n := by
  classical
  induction n with
  | zero =>
    let X := {x : G // (2^0 : ℕ) • x = 0}
    have zero (x : X) : x.val = 0 := by simpa using x.property
    let f : X → Unit := fun _ => ()
    have inj : Function.Injective f := fun x y _ => Subtype.ext ((zero x).trans (zero y).symm)
    exact ⟨Finite.of_injective f inj, (Nat.card_le_card_of_injective f inj).trans
      (by simp [Nat.card_unique])⟩
  | succ n ih =>
    let X := {x : G // (2^(n+1) : ℕ) • x = 0}
    let Y := {x : G // (2^n : ℕ) • x = 0}
    letI : Finite Y := ih.1
    letI : Nonempty X := ⟨⟨0,smul_zero _⟩⟩
    let f : X → Y := fun x => ⟨(2:ℕ) • x.val,by
      rw [← mul_smul,← pow_succ]
      exact x.property⟩
    -- Choose a reference only in each occupied fibre.
    let ref := Function.invFun f
    let delta : X → G := fun x => x.val - (ref (f x)).val
    have kill (x : X) : (2:ℕ) • delta x = 0 := by
      have h : f (ref (f x)) = f x := Function.invFun_eq (f := f) ⟨x,rfl⟩
      unfold delta
      rw [smul_sub,sub_eq_zero]
      exact congrArg Subtype.val h.symm
    let code : X → Y × Bool := fun x => (f x, decide (delta x = 0))
    have inj : Function.Injective code := by
      intro x y eq
      have sameImage : f x = f y := congrArg Prod.fst eq
      have bit : decide (delta x = 0) = decide (delta y = 0) := congrArg Prod.snd eq
      have iffzero : delta x = 0 ↔ delta y = 0 := decide_eq_decide.mp bit
      have de : delta x = delta y := by
        by_cases h : delta x = 0
        · exact h.trans (iffzero.mp h).symm
        · exact unique _ _ h (mt iffzero.mpr h) (kill x) (kill y)
      unfold delta at de
      rw [sameImage] at de
      exact Subtype.ext (sub_left_injective de)
    refine ⟨Finite.of_injective code inj,(Nat.card_le_card_of_injective code inj).trans ?_⟩
    rw [Nat.card_prod,show Nat.card Bool = 2 by simp [Nat.card_eq_fintype_card],pow_succ]
    exact Nat.mul_le_mul_right 2 ih.2

theorem n23PrimaryPointCardinality (S : AddSubgroup G) [Finite S] (a d' : ℕ)
    (odd : Odd d') (size : Nat.card S = 2^a * d')
    (unique : ∀ x y : G, x ≠ 0 → y ≠ 0 → (2:ℕ) • x = 0 → (2:ℕ) • y = 0 → x = y) :
    (∀ n : ℕ, Finite {x : G // (2^n : ℕ) • x = 0} ∧
      Nat.card {x : G // (2^n : ℕ) • x = 0} ≤ 2^n) ∧
    Nat.card {x : G // (2^a : ℕ) • x = 0} = 2^a ∧
    ∀ x : G, (2^a : ℕ) • x = 0 → x ∈ S := by
  have bounds := n23DoubleBound unique
  let T := {x : G // (2^a : ℕ) • x = 0}
  letI : Finite T := (bounds a).1
  let U := S.toSubgroup
  letI : Finite U := inferInstanceAs (Finite S)
  let P := n23PowerKernel U (2^a)
  have count : Nat.card P = 2^a := (n23DualPrimaryKernel U a d' odd size).1
  let f : P → T := fun x => ⟨x.val.val.toAdd,by
    have h : x.val ^ (2^a : ℕ) = 1 := (n23PowerKernel_mem U _ _).mp x.property
    have h' : x.val.val ^ (2^a : ℕ) = 1 := congrArg Subtype.val h
    exact congrArg (fun z : Multiplicative G => z.toAdd) h'⟩
  have inj : Function.Injective f := by
    intro x y h
    have eq : x.val.val.toAdd = y.val.val.toAdd := congrArg (fun z : T => z.val) h
    apply Subtype.ext
    apply Subtype.ext
    exact Multiplicative.toAdd.injective eq
  have eq : Nat.card T = 2^a :=
    le_antisymm (bounds a).2 (count.symm.trans_le (Nat.card_le_card_of_injective f inj))
  have bij := (Nat.bijective_iff_injective_and_card f).mpr ⟨inj,count.trans eq.symm⟩
  refine ⟨bounds,eq,?_⟩
  intro x hx
  obtain ⟨y,hy⟩ := bij.2 ⟨x,hx⟩
  have he : y.val.val.toAdd = x := congrArg Subtype.val hy
  rw [← he]
  exact y.val.property

#print axioms n23PrimaryPointCardinality
end Q484
