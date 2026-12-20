import Q484.CrystalFull.JetDefect
import Q484.CrystalFull.JetDefectZero
import Q484.CrystalFull.JetPartialCommute

namespace Q484.CrystalFull
open MvPowerSeries
variable {σ F : Type*} [Field F] [CharZero F]

set_option maxHeartbeats 1200000 in
theorem jetDefect_propagation
    (X Y b C B α β k l : MvPowerSeries (Option σ) F)
    (v w : σ → MvPowerSeries (Option σ) F)
    (curve : Y^2 = 4*X^3-2*C*X-B)
    (hk : 6*k = C*β) (hl : 2*l = β)
    (hc : pderiv none C = -4*α*C-3*β*B)
    (hv : ∀ j, pderiv none (v j) = α*v j+β*w j)
    (hw : ∀ j, pderiv none (w j) = -k*v j-α*w j)
    (jc : ∀ j, pderiv (some j) C = 0) (ja : ∀ j, pderiv (some j) α = 0)
    (jb : ∀ j, pderiv (some j) β = 0) (jk : ∀ j, pderiv (some j) k = 0)
    (jl : ∀ j, pderiv (some j) l = 0)
    (jx : ∀ j, pderiv (some j) X = Y*v j)
    (jy : ∀ j, pderiv (some j) Y = (6*X^2-C)*v j)
    (jt : ∀ j, pderiv (some j) b = X*v j+w j) :
    let E := pderiv none X - (β*Y*b - 2*β*X^2 - 2*α*X + 4*k)
    let G := pderiv none Y - (β*(6*X^2-C)*b - (3*α+3*β*X)*Y)
    let T := pderiv none b - ((β*X-α)*b-l*Y)
    (∀ n, coeff (Finsupp.single none n) E = 0) →
    (∀ n, coeff (Finsupp.single none n) G = 0) →
    (∀ n, coeff (Finsupp.single none n) T = 0) →
    E = 0 ∧ G = 0 ∧ T = 0 := by
  intro E G T he hg ht
  let g : Fin 3 → MvPowerSeries (Option σ) F := ![E,G,T]
  let s : σ → Fin 3 → Finset (Fin 3) := fun _ => ![{1},{0},{0}]
  let A : σ → Fin 3 → Fin 3 → MvPowerSeries (Option σ) F :=
    fun j i _ => ![v j,12*X*v j,v j] i
  have h := jet_defect_zero g s A (by
    intro i n
    fin_cases i
    · exact he n
    · exact hg n
    · exact ht n) (by
    intro j i
    have prop := jetDefect_variation (pderiv none) (pderiv (some j))
      (jetPartialCommute _ _) X Y b C B α β k l (v j) (w j)
      curve hk hl hc (hv j) (hw j) (jc j) (ja j) (jb j) (jk j) (jl j)
      (jx j) (jy j) (jt j)
    change pderiv (some j) E = v j*G ∧ pderiv (some j) G = 12*X*v j*E ∧
      pderiv (some j) T = v j*E at prop
    fin_cases i <;> simp [g,s,A,prop.1,prop.2.1,prop.2.2])
  exact ⟨h 0,h 1,h 2⟩

end Q484.CrystalFull
