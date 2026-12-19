import Q484.SignedFull.SinglePoincareTotalV7

namespace Q484.Height
open Q484.Main Q484.Stopping

theorem singleJointCast30 {A B : Type} [Fintype A] [Fintype B]
    {F : Set (A → ℤ)} {G : Set (B → ℤ)} {P : Finset ℕ} {q m : ℕ}
    (hf : m = sampledIndex F P q) (hg : m = sampledIndex G P q)
    (k : ℕ) {X : ℕ → Type*} (x : X (m ^ k))
    (test : ∀ n, X n → Prop) (hx : test (m ^ k) x) :
    test (sampledIndex F P q ^ k) ((congrArg (fun i => i ^ k) hf) ▸ x) ∧
    test (sampledIndex G P q ^ k) ((congrArg (fun i => i ^ k) hg) ▸ x) := by
  have move (n : ℕ) (h : m ^ k = n) : test n (h ▸ x) := by
    subst n
    exact hx
  exact ⟨move _ (congrArg (fun i => i ^ k) hf), move _ (congrArg (fun i => i ^ k) hg)⟩

def singleZModCast30 {n m : ℕ} (h : n = m) (x : ZMod n) : ZMod m :=
  h ▸ x

theorem singleJointRootCast30 {n m : ℕ} (h : n = m)
    {K : Type*} [Field K] (ζ : K) (root : ζ ^ n = 1)
    (χ : ZMod n → K) (hχ : ∀ a, χ a = ζ ^ a.val)
    {d : ℕ} (g : (Matrix (Fin d) (Fin d) (ZMod n))ˣ)
    (v : Fin d → ZMod n) :
    ζ ^ m = 1 ∧
    (∀ a : ZMod n, χ a = ζ ^ (singleZModCast30 h a).val) ∧
    ∃ g' : (Matrix (Fin d) (Fin d) (ZMod m))ˣ,
      (∀ i j, g'.val i j = singleZModCast30 h (g.val i j)) ∧
      (∀ i j, g'.inv i j = singleZModCast30 h (g.inv i j)) ∧
      g'.val.mulVec (singleZModCast30 h ∘ v) =
        singleZModCast30 h ∘ (g.val.mulVec v) := by
  subst m
  exact ⟨root, hχ, g, fun _ _ => rfl, fun _ _ => rfl, rfl⟩

#print axioms singleJointCast30
#print axioms singleJointRootCast30
end Q484.Height
