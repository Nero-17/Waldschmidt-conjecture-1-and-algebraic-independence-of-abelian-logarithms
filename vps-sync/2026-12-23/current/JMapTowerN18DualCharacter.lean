import Q484.Height.CharacterPushout
import Q484.Height.OrientedWeil
import Q484.Height.DualKummer

namespace Q484.Height
variable {I A L : Type} [LinearOrder I] [AddCommGroup A] [Field L]
  {H : PairIndex I → Type} [∀ j, AddCommGroup (H j)]
  (π : ∀ j, H j →+ A) (j : PairIndex I)

def n18FirstAxis : H j →+ characterFibre π j where
  toFun h := ⟨(Pi.single j.val.1 (π j h), h), by change π j h = (Pi.single j.val.1 (π j h) : I → A) j.val.1; simp⟩
  map_zero' := by apply Subtype.ext; simp
  map_add' x y := by
    apply Subtype.ext
    apply Prod.ext
    · funext k
      by_cases hk : k = j.val.1 <;> simp [Pi.single_apply,hk]
    · rfl

def n18OtherAxis (k : I) (hk : j.val.1 ≠ k) : A →+ characterFibre π j where
  toFun a := ⟨(Pi.single k a, 0), by change π j 0 = (Pi.single k a : I → A) j.val.1; simp [hk]⟩
  map_zero' := by apply Subtype.ext; simp
  map_add' x y := by
    apply Subtype.ext
    apply Prod.ext
    · funext r
      by_cases hr : r = k <;> simp [Pi.single_apply,hr]
    · exact (zero_add _).symm

/-- The character pushout maps back to the original extension on its first
axis. Every other axis has an explicit additive splitting. -/
theorem n18CharacterAxes (i : ∀ k, Additive Lˣ →+ H k)
    (hex : ∀ k y, π k y = 0 ↔ ∃ z, i k z = y)
    (hp : ∀ k, Function.Surjective (π k)) (hi : Function.Injective (i j)) :
    ∃! u : characterFibre π j →+ H j,
      (∀ x, u (characterProjection π j x) = fibreComponent π j x) ∧
      (∀ z, u (characterInjection π j i hex z) = i j z) ∧
      (∀ h, u (n18FirstAxis π j h) = h) ∧
      ∀ (k : I) (hk : j.val.1 ≠ k) a,
        (n18OtherAxis π j k hk a).val.1 = Pi.single k a ∧
        u (n18OtherAxis π j k hk a) = 0 := by
  obtain ⟨u,hu,uniq⟩ := character_pushout π j i hex hp hi
    (fibreComponent π j) (i j) (fun _ => rfl)
  have eval (x : characterFibre π j) : u x = x.val.2 := by
    obtain ⟨y,rfl⟩ := characterProjection_surjective π j hp x
    exact hu.1 y
  exact ⟨u,⟨hu.1,hu.2,fun h => eval _,fun k hk a => ⟨rfl,eval _⟩⟩,
    fun v hv => uniq v ⟨hv.1,hv.2.1⟩⟩

/-- A pullback along the first projection is the single-coordinate
functional. This determines its dual marking by perfectness. -/
theorem n18DualCharacter {K : Type} [Field K] [Fintype I]
    (B : (K × K) →ₗ[K] (K × K) →ₗ[K] K)
    (alt : ∀ x, B x x = 0) (perfect : ∀ x, (∀ y, B x y = 0) → x = 0)
    (q : I → K × K) :
    (∃! w : I → K × K, ∀ x : I → K × K,
       (∑ k, B (w k) (x k)) = B (q j.val.2) (x j.val.1)) ∧
    ∀ x : I → K × K,
       (∑ k, B ((Pi.single j.val.1 (q j.val.2) : I → K × K) k) (x k)) =
       -(B (1,0) (0,1) * markDet (x j.val.1) (q j.val.2)) := by
  have pull (x : I → K × K) :
      (∑ k, B ((Pi.single j.val.1 (q j.val.2) : I → K × K) k) (x k)) =
        B (q j.val.2) (x j.val.1) := by
    rw [Finset.sum_eq_single j.val.1]
    · simp
    · intro k _ hk
      simp [Pi.single_eq_of_ne hk]
    · simp
  refine ⟨⟨Pi.single j.val.1 (q j.val.2),pull,?_⟩,?_⟩
  · intro w hw
    funext k
    apply sub_eq_zero.mp
    apply perfect
    intro y
    have h := (hw (Pi.single k y)).trans (pull (Pi.single k y)).symm
    have test (v : I → K × K) :
        (∑ t, B (v t) ((Pi.single k y : I → K × K) t)) = B (v k) y := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro t _ ht
        simp [Pi.single_eq_of_ne ht]
      · simp
    rw [test,test] at h
    rw [map_sub,LinearMap.sub_apply,h,sub_self]
  · intro x
    rw [pull,oriented_weil B alt]
    unfold markDet
    ring
end Q484.Height
