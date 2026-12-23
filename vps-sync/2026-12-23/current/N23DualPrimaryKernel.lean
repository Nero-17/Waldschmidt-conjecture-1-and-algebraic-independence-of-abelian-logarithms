import Mathlib

namespace Q484
noncomputable section
set_option maxHeartbeats 1800000

variable {G : Type*} [CommGroup G]

def n23PowerKernel (S : Subgroup G) (m : ℕ) : Subgroup S :=
  (powMonoidHom (α := S) m).ker

theorem n23PowerKernel_mem (S : Subgroup G) (m : ℕ) (x : S) :
    x ∈ n23PowerKernel S m ↔ x ^ m = 1 := Iff.rfl

private theorem n23KilledCard {B : Type*} [CommGroup B] [Finite B]
    (T : Subgroup B) {m n : ℕ} (cop : m.Coprime n)
    (kill : ∀ x ∈ T, x ^ m = (1 : B)) : (Nat.card T).Coprime n := by
  apply Nat.coprime_of_dvd'
  intro p hp hT hn
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' p hT
  have he : x ^ m = 1 := Subtype.ext (kill x.val x.property)
  have hm : p ∣ m := by rw [← hx]; exact orderOf_dvd_iff_pow_eq_one.mpr he
  have h := Nat.dvd_gcd hm hn
  rw [cop.gcd_eq_one] at h
  exact h

private theorem n23KernelCard (S : Subgroup G) [Finite S] {m n : ℕ}
    (cop : m.Coprime n) (size : Nat.card S = m*n) :
    Nat.card (n23PowerKernel S m) = m := by
  let f : S →* S := powMonoidHom m
  have prod : Nat.card f.ker * Nat.card f.range = m*n :=
    (Subgroup.card_ker_mul_card_range f).trans size
  have kerCop : (Nat.card f.ker).Coprime n :=
    n23KilledCard f.ker cop (fun _ hx => hx)
  have rangeCop : (Nat.card f.range).Coprime m := by
    apply n23KilledCard f.range cop.symm
    rintro _ ⟨x,rfl⟩
    change (x ^ m) ^ n = 1
    rw [← pow_mul,← size,pow_card_eq_one']
  change Nat.card f.ker = m
  apply Nat.dvd_antisymm
  · exact kerCop.dvd_of_dvd_mul_right ⟨Nat.card f.range,prod.symm⟩
  · exact rangeCop.symm.dvd_of_dvd_mul_right ⟨n,prod⟩

theorem n23DualPrimaryKernel (S : Subgroup G) [Finite S] (a d' : ℕ)
    (odd : Odd d') (size : Nat.card S = 2^a * d') :
    let P := n23PowerKernel S (2^a)
    let D := n23PowerKernel S d'
    Nat.card P = 2^a ∧ Nat.card D = d' ∧
    (∀ x : S, x ∈ P ↔ x ^ (2^a) = 1) ∧
    (∀ x : S, x ∈ D ↔ x ^ d' = 1) ∧
    (∃ e : (P × D) ≃* S, ∀ x : P, ∀ y : D, e (x,y) = (x : S) * (y : S)) ∧
    ∀ x : S, x ∈ P ↔ ∃ n : ℕ, x ^ (2^n) = 1 := by
  intro P D
  have cop : Nat.Coprime (2^a) d' := odd.coprime_two_left.pow_left a
  have pcard : Nat.card P = 2^a := n23KernelCard S cop size
  have dcard : Nat.card D = d' := n23KernelCard S cop.symm (size.trans (Nat.mul_comm _ _))
  let f : P × D →* S :=
    { toFun := fun z => z.1.val * z.2.val
      map_one' := one_mul _
      map_mul' := fun x y => mul_mul_mul_comm x.1.val y.1.val x.2.val y.2.val }
  have inj : Function.Injective f := by
    apply (injective_iff_map_eq_one f).mpr
    rintro ⟨x,y⟩ h
    change x.val * y.val = 1 at h
    have hp : x.val ^ (2^a) = 1 := x.property
    have hd : y.val ^ d' = 1 := y.property
    have hx : x.val ^ d' = 1 := by
      have he := congrArg (fun z : S => z ^ d') h
      simpa only [mul_pow,hd,mul_one,one_pow] using he
    have ord : orderOf x.val ∣ Nat.gcd (2^a) d' :=
      Nat.dvd_gcd (orderOf_dvd_iff_pow_eq_one.mpr hp) (orderOf_dvd_iff_pow_eq_one.mpr hx)
    rw [cop.gcd_eq_one] at ord
    have x1 : x.val = 1 := orderOf_eq_one_iff.mp (Nat.dvd_one.mp ord)
    rw [x1,one_mul] at h
    exact Prod.ext (Subtype.ext x1) (Subtype.ext h)
  have bij : Function.Bijective f := by
    apply (Nat.bijective_iff_injective_and_card f).mpr
    exact ⟨inj,by rw [Nat.card_prod,pcard,dcard,size]⟩
  refine ⟨pcard,dcard,n23PowerKernel_mem S _,n23PowerKernel_mem S _,
    ⟨MulEquiv.ofBijective f bij,fun _ _ => rfl⟩,?_⟩
  intro x
  constructor
  · exact fun hx => ⟨a,hx⟩
  · rintro ⟨n,hn⟩
    have c : (orderOf x).Coprime d' :=
      Nat.Coprime.of_dvd_left (orderOf_dvd_iff_pow_eq_one.mpr hn)
        (odd.coprime_two_left.pow_left n)
    have h := orderOf_dvd_natCard x
    rw [size] at h
    exact orderOf_dvd_iff_pow_eq_one.mp (c.dvd_of_dvd_mul_right h)

#print axioms n23DualPrimaryKernel
end
end Q484
