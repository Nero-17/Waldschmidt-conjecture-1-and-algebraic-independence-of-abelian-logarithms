import Q484.Signed.SelmerSignedGroup
namespace Q484.Signed

/-- Local Tate duality at finite level and the inverse limit property of the
first variable imply surjectivity on the entire character group of the direct limit. -/
theorem unified_tate_surjective {p : ℕ} [Fact p.Prime]
    {U V : ℕ → Type*} [∀ n, AddCommGroup (U n)] [∀ n, AddCommGroup (V n)]
    {J : Type*} [AddCommGroup J]
    (up : ∀ n m, n ≤ m → U n →+ U m) [DirectedSystem U (up · · ·)]
    (down : ∀ n, V (n+1) →+ V n) (proj : ∀ n, J →+ V n)
    (f : ∀ n, V n →+ U n →+ ZMod (p ^ n))
    (adj : ∀ n t w, f (n+1) t (up n (n+1) (Nat.le_succ n) w) =
      ↑(p * (f n (down n t) w).val))
    (compat : ∀ n j, down n (proj (n+1) j) = proj n j)
    (finiteDuality : ∀ n, Function.Bijective (kummerCirclePair p n (f n)))
    (inverseLimit : ∀ v : ∀ n, V n, (∀ n, down n (v (n+1)) = v n) →
      ∃ j : J, ∀ n, proj n j = v n) :
    Function.Surjective (selmerSignedPairing p up down proj f adj compat).choose := by
  intro χ
  have layer (n : ℕ) : ∃ v, kummerCirclePair p n (f n) v = χ.comp (tateInc up n) :=
    (finiteDuality n).2 _
  choose v hv using layer
  have coherent (n : ℕ) : down n (v (n+1)) = v n := by
    apply (finiteDuality n).1
    apply AddMonoidHom.ext
    intro w
    rw [← kummerCirclePair_adj p n (f n) (f (n+1)) (up n (n+1) (Nat.le_succ n))
      (down n) (adj n) (v (n+1)) w, hv (n+1), hv n, AddMonoidHom.comp_apply,
      AddMonoidHom.comp_apply, tateInc_coherent]
  obtain ⟨j,hj⟩ := inverseLimit v coherent
  refine ⟨j,?_⟩
  apply AddMonoidHom.ext
  intro b
  obtain ⟨n,w,rfl⟩ := tateInc_cover up b
  rw [(selmerSignedPairing p up down proj f adj compat).choose_spec, hj]
  exact DFunLike.congr_fun (hv n) w

#print axioms unified_tate_surjective
end Q484.Signed
