import Q484.CrystalFull.TransportFreeAdd20
import Q484.CrystalFull.TransportFreeComp20
import Q484.CrystalFull.TransportFreeScale20
namespace Q484.CrystalFull.FreePDFlow
noncomputable section
open scoped Classical
variable {U S : Type*} [CommRing U] [CommRing S] [Algebra U S] {I : Ideal U}
  (F : FreePDFlow U S) (d : DividedPowers I)

def divided : DividedPowers (I.comap F.ε.toRingHom) where
  dpow n x := if F.ε x ∈ I then F.γ d n x else 0
  dpow_null := by
    intro n x hx
    change F.ε x ∉ I at hx
    rw [if_neg hx]
  dpow_zero := by
    intro x hx
    change F.ε x ∈ I at hx
    rw [if_pos hx,F.γ_zero]
  dpow_one := by
    intro x hx
    change F.ε x ∈ I at hx
    rw [if_pos hx,F.γ_one d hx]
  dpow_mem := by
    intro n x hn hx
    change F.ε x ∈ I at hx
    rw [if_pos hx]
    exact F.γ_mem d hx hn
  dpow_add := by
    intro n x y hx hy
    change F.ε x ∈ I at hx
    change F.ε y ∈ I at hy
    have h : F.ε (x+y) ∈ I := by rw [map_add]; exact I.add_mem hx hy
    simp only [if_pos h,if_pos hx,if_pos hy]
    exact F.γ_add d hx hy n
  dpow_mul := by
    intro n a x hx
    change F.ε x ∈ I at hx
    have h : F.ε (a*x) ∈ I := by rw [map_mul]; exact I.mul_mem_left _ hx
    rw [if_pos h,if_pos hx]
    exact F.γ_mul d hx n a
  mul_dpow := by
    intro m n x hx
    change F.ε x ∈ I at hx
    simp only [if_pos hx]
    exact F.mul_γ d hx m n
  dpow_comp := by
    intro m n x hn hx
    change F.ε x ∈ I at hx
    simp only [if_pos hx,if_pos (F.γ_mem d hx hn)]
    exact F.γ_comp d hx m n hn

theorem divided_apply {x : S} (hx : F.ε x ∈ I) (n : ℕ) :
    (F.divided d).dpow n x = F.γ d n x := if_pos hx

theorem divided_deriv {x : S} (hx : F.ε x ∈ I) (n : ℕ) :
    F.δ ((F.divided d).dpow (n+1) x) = (F.divided d).dpow n x * F.δ x := by
  rw [F.divided_apply d hx,F.divided_apply d hx,F.γ_deriv]

#print axioms divided
#print axioms divided_deriv
end
end Q484.CrystalFull.FreePDFlow
