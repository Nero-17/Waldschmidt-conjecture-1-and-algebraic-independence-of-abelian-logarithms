import Q484.SignedFull.SingleJointCast30

namespace Q484.Height
open Q484.Main Q484.Stopping

theorem singleJointCharacter32 {A B : Type} [Fintype A] [Fintype B]
    {F : Set (A → ℤ)} {G : Set (B → ℤ)} {P : Finset ℕ} {q m : ℕ}
    (hf : m = sampledIndex F P q) (hg : m = sampledIndex G P q)
    (k : ℕ) {K : Type*} [Field K] {d : ℕ} (ζ : K) :
    let n := sampledIndex F P q ^ k
    let n' := sampledIndex G P q ^ k
    let h : n = n' := congrArg (fun i : ℕ => i ^ k) (hf.symm.trans hg)
    let Y := Multiplicative (Fin d → ZMod n)
    let Y' := Multiplicative (Fin d → ZMod n')
    let move := fun x : Y => Multiplicative.ofAdd (singleZModCast30 h ∘ x.toAdd)
    ζ ^ n = 1 →
    ∀ (χ : Y → Y →* Kˣ), Function.Injective χ →
      (∀ x y, (χ x y : K) = ζ ^ (dotProduct x.toAdd y.toAdd).val) →
      ∀ g : (Matrix (Fin d) (Fin d) (ZMod n))ˣ,
      ζ ^ n' = 1 ∧
      ∃ (χ' : Y' → Y' →* Kˣ) (g' : (Matrix (Fin d) (Fin d) (ZMod n'))ˣ),
        Function.Injective χ' ∧
        (∀ x y, (χ' x y : K) = ζ ^ (dotProduct x.toAdd y.toAdd).val) ∧
        (∀ x y, χ' (move x) (move y) = χ x y) ∧
        (∀ i j, g'.val i j = singleZModCast30 h (g.val i j)) ∧
        (∀ i j, g'.inv i j = singleZModCast30 h (g.inv i j)) ∧
        (∀ v, g'.val.mulVec (singleZModCast30 h ∘ v) =
          singleZModCast30 h ∘ (g.val.mulVec v)) ∧
        (∀ v, g'.inv.mulVec (singleZModCast30 h ∘ v) =
          singleZModCast30 h ∘ (g.inv.mulVec v)) := by
  generalize sampledIndex F P q = u at hf ⊢
  generalize sampledIndex G P q = w at hg ⊢
  subst u
  subst w
  intro n n' h Y Y' move hroot χ hinj hval g
  exact ⟨hroot, χ, g, hinj, hval, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩

#print axioms singleJointCharacter32
end Q484.Height
