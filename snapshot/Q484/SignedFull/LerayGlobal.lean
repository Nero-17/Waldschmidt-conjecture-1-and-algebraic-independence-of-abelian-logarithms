import Q484.SignedFull.LerayLocal

namespace Q484.Signed
noncomputable section

variable {R : Type*} [CommRing R] {A B : ℕ → Type*}
  [∀ n, AddCommGroup (A n)] [∀ n, Module R (A n)]
  [∀ n, AddCommGroup (B n)] [∀ n, Module R (B n)]

def lerayLimit (t : ∀ n, A (n+1) →ₗ[R] A n) : Submodule R (∀ n, A n) where
  carrier := {x | ∀ n, t n (x (n+1)) = x n}
  zero_mem' := fun _ => map_zero _
  add_mem' := by
    intro x y hx hy n
    exact (map_add _ _ _).trans (congrArg₂ (· + ·) (hx n) (hy n))
  smul_mem' := by
    intro a x hx n
    exact (map_smul _ _ _).trans (congrArg (a • ·) (hx n))

variable (t : ∀ n, A (n+1) →ₗ[R] A n) (u : ∀ n, B (n+1) →ₗ[R] B n)
  (i : ∀ n, A n →ₗ[R] B n)
  (natural : ∀ n a, u n (i (n+1) a) = i n (t n a))

def lerayMap (comm : ∀ n a, u n (i (n+1) a) = i n (t n a)) :
    lerayLimit t →ₗ[R] lerayLimit u where
  toFun x := ⟨fun n => i n (x.val n),fun n => (comm n _).trans (congrArg (i n) (x.property n))⟩
  map_add' x y := Subtype.ext (funext fun n => map_add (i n) _ _)
  map_smul' a x := Subtype.ext (funext fun n => map_smul (i n) _ _)

include natural in
/-- The local maps are required only on the tail after the primes
stop splitting. No surjectivity is needed at any finite layer. -/
theorem leray_limit_equiv (p : ℕ) [Fact p.Prime]
    (inj : ∀ n, Function.Injective (i n))
    (N : ℕ) {J : Type*} (M : J → Type*) [∀ j, AddCommGroup (M j)]
    [∀ j, Module ℤ_[p] (M j)] [∀ j, Module.Finite ℤ_[p] (M j)]
    (F : ∀ j, ℕ → Module.End ℤ_[p] (M j))
    (next : ∀ j n, F j (n+1) = (F j n)^p)
    (δ : ∀ j n, B (N+n) → M j)
    (exactness : ∀ n b, (∀ j, δ j n b = 0) → ∃ a, i (N+n) a = b)
    (fixed : ∀ j n b, F j n (δ j n b) = δ j n b)
    (mackey : ∀ j n b, δ j n (u (N+n) b) =
      ∑ k ∈ Finset.range p, (F j n ^ k) (δ j (n+1) b)) :
    ∃ e : lerayLimit t ≃ₗ[R] lerayLimit u, ∀ x n, (e x).val n = i n (x.val n) := by
  let f := lerayMap t u i natural
  have hi : Function.Injective f := by
    intro x y h
    exact Subtype.ext (funext fun n => inj n (congrFun (congrArg Subtype.val h) n))
  have hs : Function.Surjective f := by
    intro y
    have zero (j : J) : ∀ n, δ j n (y.val (N+n)) = 0 := by
      apply leray_norm_zero p (F j) (next j) _ (fun n => fixed j n _)
      intro n
      exact (congrArg (δ j n) (y.property (N+n))).symm.trans (mackey j n _)
    have pre (n : ℕ) : ∃ a, i n a = y.val n := by
      have down (k : ℕ) : (∃ a, i (n+k) a = y.val (n+k)) → ∃ a, i n a = y.val n := by
        induction k with
        | zero => exact id
        | succ k ih =>
          rintro ⟨a,ha⟩
          apply ih
          exact ⟨t (n+k) a,(natural (n+k) a).symm.trans
            ((congrArg (u (n+k)) ha).trans (y.property (n+k)))⟩
      apply down N
      rw [Nat.add_comm]
      exact exactness n _ (fun j => zero j n)
    choose x hx using pre
    have hx' : x ∈ lerayLimit t := by
      intro n
      apply inj n
      rw [← natural,hx,hx,y.property n]
    exact ⟨⟨x,hx'⟩,Subtype.ext (funext hx)⟩
  exact ⟨LinearEquiv.ofBijective f ⟨hi,hs⟩,fun _ _ => rfl⟩

end
end Q484.Signed
