import Q484.CrystalFull.Deuring72VeluComplex
import Q484.MixedSlots.ThreeShiftMapCosets
import Q484.MixedSlots.FirstPeriodVelu

namespace Q484.CrystalFull
open Q484.MixedSlots
open scoped PeriodPair
set_option maxHeartbeats 1800000

theorem deuring72_velu_restrict24 {K D G T V : Type} [Field K] [AddCommGroup D]
    [AddCommGroup G] [AddCommGroup T] [AddCommGroup V]
    (σ : K →+* ℂ) (x y : D → K) (a₂ : ℂ)
    (L L' : PeriodPair) (exp : ℂ →+ G) (sur : Function.Surjective exp)
    (ker : ∀ z, exp z = 0 ↔ z ∈ L.lattice)
    (ι : D →+ G) (inj : Function.Injective ι)
    (coord : ∀ P : D, P ≠ 0 → ∀ z : ℂ, exp z = ι P →
      σ (x P) = ℘[L] z - a₂/3 ∧ σ (y P) = ℘'[L] z / 2)
    (H : AddSubgroup D) [Fintype H]
    (wide : ∀ z, exp z ∈ H.map ι ↔ z ∈ L'.lattice)
    (exp' : ℂ →+ T) (sur' : Function.Surjective exp')
    (ker' : ∀ z, exp' z = 0 ↔ z ∈ L'.lattice)
    (j : V →+ T) (hj : Function.Injective j)
    (chart : ∀ z : ℂ, z ∉ L'.lattice → ∀ a b : K,
      σ a = ℘[L'] z - a₂/3 → σ b = ℘'[L'] z / 2 → ∃ v, j v = exp' z) :
    ∃ φ : D →+ V, (∀ P z, exp z = ι P → exp' z = j (φ P)) ∧
      ∃ q : G →+ T, Function.Surjective q ∧ (∀ z, q (exp z) = exp' z) ∧
      q.comp ι = j.comp φ ∧ q.ker = H.map ι ∧ φ.ker = H ∧
      Nat.card q.ker = Fintype.card H ∧ Nat.card φ.ker = Fintype.card H := by
  classical
  choose r hr using fun h : H => sur (ι h.val)
  obtain ⟨e,he⟩ := threeShiftMapCosets L L' exp ker H ι inj wide r hr
  obtain ⟨q,_,hq,_,_⟩ := deuring72_velu_quotient H ι inj L' exp sur wide exp' sur' ker'
  have liftPoint (P : D) : ∃ v, j v = q (ι P) := by
    obtain ⟨z,hz⟩ := sur (ι P)
    rw [← hz,hq]
    by_cases away : z ∈ L'.lattice
    · exact ⟨0,(map_zero j).trans ((ker' z).mpr away).symm⟩
    have hP : P ∉ H := fun h => away ((wide z).mp ⟨P,h,hz.symm⟩)
    have zero : r 0 ∈ L.lattice := (ker _).mp (by rw [hr]; exact map_zero ι)
    obtain ⟨ax,ay⟩ := threeShiftVelu L L' r e he zero a₂ z
    have tr (h : H) : σ (x (P+h.val)) = ℘[L] (z+r h) - a₂/3 ∧
        σ (y (P+h.val)) = ℘'[L] (z+r h) / 2 := by
      apply coord
      · intro hzero
        apply hP
        rw [eq_neg_of_add_eq_zero_left hzero]
        exact H.neg_mem h.property
      · rw [map_add,hz,hr,map_add]
    apply chart z away ((∑ h : H, x (P+h.val)) - ∑ h ∈ Finset.univ.erase (0:H), x h.val)
      (∑ h : H, y (P+h.val))
    · rw [map_sub,map_sum,map_sum,ax]
      refine congrArg₂ (· - ·) (Finset.sum_congr rfl fun h _ => (tr h).1) ?_
      apply Finset.sum_congr rfl
      intro h hh
      exact (coord h.val (fun h0 => (Finset.mem_erase.mp hh).1 (Subtype.ext h0)) _ (hr h)).1
    · rw [map_sum,ay]
      exact Finset.sum_congr rfl fun h _ => (tr h).2
  choose f hf using liftPoint
  let φ : D →+ V := {
    toFun := f
    map_zero' := hj (by rw [hf,map_zero,map_zero,map_zero])
    map_add' := fun a b => hj (by rw [hf,map_add ι,map_add q,map_add j,hf,hf]) }
  have compat : ∀ P z, exp z = ι P → exp' z = j (φ P) := by
    intro P z hz
    exact (hq z).symm.trans ((congrArg q hz).trans (hf P).symm)
  exact ⟨φ,compat,firstPeriodVelu H ι inj L' exp sur wide exp' sur' ker' j hj φ compat⟩

#print axioms deuring72_velu_restrict24
end Q484.CrystalFull
