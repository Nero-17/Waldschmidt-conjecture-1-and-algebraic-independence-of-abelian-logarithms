import Q484.CrystalFull.JetHorizontalFlow
import Q484.CrystalFull.JetInvariantFamily

namespace Q484.CrystalFull
open MvPowerSeries
variable {σ G F K : Type*} [Fintype σ] [AddCommGroup G] [Field F] [CharZero F]
  [Field K] [CharZero K] [Algebra F K]

set_option maxHeartbeats 1900000 in
theorem jetTorsionFamily (D : Derivation F K K)
    (ι : PowerSeries F →+* K) (inj : Function.Injective ι)
    (diff : ∀ f, D (ι f) = ι (PowerSeries.derivative f))
    (x y b c B α β k l : PowerSeries F)
    (smooth : (2*ι c)^3-27*(ι B)^2 ≠ 0)
    (hk : 6*k = c*β) (hl : 2*l = β)
    (P : G → JetPoint K)
    (curve : ∀ U, U ≠ 0 → (P U).y^2 = 4*(P U).x^3-2*ι c*(P U).x-ι B)
    (chord : ∀ U V, U ≠ 0 → V ≠ 0 → U ≠ V → U ≠ -V →
      ∃ a, JetChord (P U) (P V) (P (U+V)) a)
    (nz : ∀ U, (2 : ℕ) • U ≠ 0 → (P U).y ≠ 0)
    (n m : ℕ) (hn : 0 < n) (hm : Odd m) (hc : Nat.Coprime m n)
    (T S : G) (hT : n • T = 0) (hS : m • S = 0) (ht : T ≠ 0) (hs : S ≠ 0)
    (hx : ι x = (P T).x) (hy : ι y = (P T).y) (hb : ι b = (P T).b)
    (dA : D (2*ι c) = -4*ι α*(2*ι c)-6*ι β*ι B)
    (dB : D (ι B) = -6*ι α*ι B-ι β*(2*ι c)^2/3)
    (v w : σ → PowerSeries F)
    (hv : ∀ j, PowerSeries.derivative (v j) = α*v j+β*w j)
    (hw : ∀ j, PowerSeries.derivative (w j) = -k*v j-α*w j) :
    ∃ X Y Z : MvPowerSeries (Option σ) F,
      jetZeroRestriction X = x ∧ jetZeroRestriction Y = y ∧ jetZeroRestriction Z = b ∧
      (∀ j, pderiv (some j) X = Y*jetULift (v j)) ∧
      (∀ j, pderiv (some j) Y = (6*X^2-jetULift c)*jetULift (v j)) ∧
      (∀ j, pderiv (some j) Z = X*jetULift (v j)+jetULift (w j)) ∧
      pderiv none X = jetULift β*Y*Z-2*jetULift β*X^2-2*jetULift α*X+4*jetULift k ∧
      pderiv none Y = jetULift β*(6*X^2-jetULift c)*Z-(3*jetULift α+3*jetULift β*X)*Y ∧
      pderiv none Z = (jetULift β*X-jetULift α)*Z-jetULift l*Y := by
  have cy : y^2 = 4*x^3-2*c*x-B := by
    apply inj
    simp only [map_sub,map_mul,map_pow,map_ofNat,hx,hy]
    exact curve T ht
  have dc : PowerSeries.derivative c = -4*α*c-3*β*B := by
    have h2 : D 2 = 0 := by rw [← one_add_one_eq_two,map_add,Derivation.map_one_eq_zero,zero_add]
    rw [Derivation.leibniz,h2,smul_zero,add_zero,smul_eq_mul,diff] at dA
    apply inj
    simp only [map_sub,map_mul,map_neg,map_ofNat]
    linear_combination dA/2
  obtain ⟨X,Y,Z,x₀,y₀,b₀,fam,jx,jy,jb⟩ := jetInvariantFamily x y b c B cy v w
  refine ⟨X,Y,Z,x₀,y₀,b₀,jx,jy,jb,?_⟩
  refine jetHorizontalFlow D ι inj diff X Y Z (jetULift c) (jetULift α) (jetULift β)
    (jetULift k) (jetULift l) _ _ smooth (by rw [jetZeroRestriction_jetULift]) ?_ ?_
    P curve chord nz n m hn hm hc T S hT hS ht hs
    (by rw [x₀,hx]) (by rw [y₀,hy]) (by rw [b₀,hb]) ?_ ?_ (jetULift B)
    (fun j => jetULift (v j)) (fun j => jetULift (w j)) fam ?_ ?_ ?_
    (jetULift_pderiv_some _) (jetULift_pderiv_some _) (jetULift_pderiv_some _)
    (jetULift_pderiv_some _) (jetULift_pderiv_some _) jx jy jb
  · simpa only [map_mul,map_ofNat] using congrArg (jetULift (σ := σ)) hk
  · simpa only [map_mul,map_ofNat] using congrArg (jetULift (σ := σ)) hl
  · simpa only [jetZeroRestriction_jetULift] using dA
  · simpa only [jetZeroRestriction_jetULift] using dB
  · simp only [jetULift_pderiv_none,dc,map_sub,map_mul,map_neg,map_ofNat]
  · intro j
    simp only [jetULift_pderiv_none,hv,map_mul,map_add]
  · intro j
    simp only [jetULift_pderiv_none,hw,map_mul,map_sub,map_neg]

end Q484.CrystalFull

