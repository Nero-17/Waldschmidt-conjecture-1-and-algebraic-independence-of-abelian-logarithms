import Q484.CrystalFull.ManyDoubleOrbit
namespace Q484.CrystalFull
open Q484.Height Q484.JointCrystal Q484.Crystal
attribute [local instance] primeFact weierstrassAction
variable {σ : Type} [DecidableEq σ] [Fintype σ]
  {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
  {E : Option σ → WeierstrassCurve.Affine K} (d : ∀ i, CurveBetti (E i) L)

theorem many_simultaneous (p : Nat.Primes) (hp : GoodPlace d p)
    (A : σ → Frame (ZMod p.val)) (ha : ∀ s, (A s).det = 1) :
    ∃ g : L ≃ₐ[K] L, reducedPair d p none g = 1 ∧
      ∀ s, (reducedPair d p (some s) g).val = A s := by
  have aux (S : Finset σ) :
      ∃ g : L ≃ₐ[K] L, reducedPair d p none g = 1 ∧
        ∀ s, (reducedPair d p (some s) g).val = if s ∈ S then A s else 1 := by
    induction S using Finset.induction_on with
    | empty => exact ⟨1,map_one _,fun s => by simp⟩
    | @insert i S hi ih =>
      obtain ⟨g,hg,he⟩ := ih
      obtain ⟨z,hz⟩ := fiveShears_surj (A i) (ha i)
      obtain ⟨k,hk,hf⟩ := hp i z
      refine ⟨k*g,by rw [map_mul,hf none (by simp),hg,one_mul],?_⟩
      intro s
      rw [map_mul,Units.val_mul,he]
      by_cases h : s = i
      · subst s
        simp [hk,hz,hi]
      · rw [hf (some s) (by simpa using h)]
        simp [h]
  obtain ⟨g,hg,he⟩ := aux Finset.univ
  exact ⟨g,hg,fun s => by simpa using he s⟩

theorem many_simultaneous_level (p : Nat.Primes) (hp : GoodPlace d p)
    (A : σ → Frame (ZMod p.val)) (ha : ∀ s, (A s).det = 1)
    {N : ℕ} (hn : N ≠ 0) (h : p.val ∣ N) :
    ∃ g : L ≃ₐ[K] L, ∀ s : σ, ∀ X : PureCopies (ZMod N),
      (doublePure N ((d none).basis N hn) ((d (some s)).basis N hn) g X).1.map
        (ZMod.castHom h (ZMod p.val)) = X.1.map (ZMod.castHom h (ZMod p.val)) ∧
      (doublePure N ((d none).basis N hn) ((d (some s)).basis N hn) g X).2.map
        (ZMod.castHom h (ZMod p.val)) = A s * X.2.map (ZMod.castHom h (ZMod p.val)) := by
  obtain ⟨g,hg,he⟩ := many_simultaneous d p hp A ha
  refine ⟨g,fun s X => ?_⟩
  simp only [doublePure_apply,
    pureBlock_reduce h _ _ ((d none).compatible hn p.property.ne_zero h),
    pureBlock_reduce h _ _ ((d (some s)).compatible hn p.property.ne_zero h)]
  rw [(d none).finiteAction,(d (some s)).finiteAction,← reducedPair_matrix,
    ← reducedPair_matrix,hg,he,Units.val_one,one_mul]
  exact ⟨rfl,rfl⟩

theorem many_shared_frame_level (p : Nat.Primes) (hp : GoodPlace d p)
    (z : σ → Fin 5 → ZMod p.val) {N : ℕ} (hn : N ≠ 0) (h : p.val ∣ N) :
    ∃ g : L ≃ₐ[K] L, ∀ X : Option σ → Frame (ZMod N), ∀ t : Option σ,
      (pureBlock N ((d t).basis N hn) g (X t)).map (ZMod.castHom h (ZMod p.val)) =
      (match t with
       | none => 1
       | some i => fiveShears (z i)) * (X t).map (ZMod.castHom h (ZMod p.val)) := by
  obtain ⟨g,hg,he⟩ := many_simultaneous d p hp (fun i => fiveShears (z i))
    (fun i => fiveShears_det (z i))
  refine ⟨g,fun X t => ?_⟩
  rw [pureBlock_reduce h _ _ ((d t).compatible hn p.property.ne_zero h),
    (d t).finiteAction,← reducedPair_matrix]
  cases t with
  | none => rw [hg]; rfl
  | some i => rw [he]; rfl

end Q484.CrystalFull
