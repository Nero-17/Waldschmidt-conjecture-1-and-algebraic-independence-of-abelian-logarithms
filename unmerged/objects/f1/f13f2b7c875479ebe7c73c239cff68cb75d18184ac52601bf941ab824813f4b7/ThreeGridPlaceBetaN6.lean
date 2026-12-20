import Q484.MixedSlots.ThreeGridBetaRead
namespace Q484.ChartPhysical
open Q484.Crystal Q484.CrystalFull Q484.Height
open scoped PeriodPair
set_option maxHeartbeats 1800000
variable {G F K k : Type} [AddCommGroup G] [Field F] [Field K] [CharZero K]
  [Field k] [DecidableEq k] [DecidableEq K] {N : ℕ}

theorem threeGridPlaceBetaN6 (card : Nat.card {P : G // N • P = 0} = N^2)
    (pos : 0 < N) (X Y : G → F) (T : G) (ht : N • T = 0) (nt : T ≠ 0)
    (sep : ∀ P, N • P = 0 → P ≠ 0 → P ≠ T → P ≠ -T → X P ≠ X T)
    (φ : F →+* ℂ) (L : PeriodPair)
    (secant : ∀ u ∉ L.lattice, ∀ w ∉ L.lattice, ℘[L] u ≠ ℘[L] w →
      ℘[L] (u+w) = ((℘'[L] u-℘'[L] w)/(2*(℘[L] u-℘[L] w)))^2 - ℘[L] u - ℘[L] w)
    (z : G → ℂ) (η : L.lattice.toAddSubgroup →+ ℂ)
    (shift : ∀ u ∉ L.lattice, ∀ v : L.lattice.toAddSubgroup,
      tracePeriodZeta L (u+v.val) = tracePeriodZeta L u + η v)
    (add : ∀ P Q, N • P = 0 → N • Q = 0 → z P + z Q - z (P+Q) ∈ L.lattice)
    (mem : ∀ P, N • P = 0 → P ≠ 0 → z P ∉ L.lattice)
    (coords : ∀ P, N • P = 0 → P ≠ 0 →
      ℘[L] (z P) = φ (X P) ∧ ℘'[L] (z P) = φ (Y P))
    (v : L.lattice.toAddSubgroup) (hv : v.val = N • z T)
    (β : F) (read : φ β = η v / N - tracePeriodZeta L (z T))
    (ψ : F →+* K) (D : WeierstrassCurve k) (E : WeierstrassCurve K)
    (e : killedBy N E.toAffine.Point ≃+ killedBy N D.toAffine.Point)
    (B : D.toAffine.Point → K) (law : JetModelSlopeLaw D E e B)
    (r : G → D.toAffine.Point)
    (ra : ∀ P Q, N • P = 0 → N • Q = 0 → r (P+Q) = r P + r Q)
    (rk : ∀ P, N • P = 0 → N • r P = 0)
    (rn : ∀ P, N • P = 0 → P ≠ 0 → r P ≠ 0)
    (ri : ∀ P Q, N • P = 0 → N • Q = 0 → r P = r Q → P = Q)
    (rc : ∀ P, N • P = 0 → P ≠ 0 →
      ψ (X P) = affineCoords E.toAffine (jetLabelPoint e (r P)) false + E.b₂/12 ∧
      ψ (Y P) = 2*affineCoords E.toAffine (jetLabelPoint e (r P)) true +
        E.a₁*affineCoords E.toAffine (jetLabelPoint e (r P)) false + E.a₃) :
    ψ β = B (r T) := by
  obtain ⟨R,hr,ho,h⟩ := threeGridBeta card pos X Y T ht nt
  have avg : β = (∑ j ∈ Finset.range N, (Y (R+j • T)-Y T)/(2*(X (R+j • T)-X T)))/(N:F) := by
    apply φ.injective
    rw [read]
    symm
    obtain ⟨t,htors,period⟩ := trace_period_vector N pos L.lattice.toAddSubgroup η z add
    obtain ⟨a,ha,he⟩ := htors T ht
    have eq : a = v := Subtype.ext (ha.trans hv.symm)
    rw [eq] at he
    rw [← he,mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr pos.ne')]
    refine h φ (fun P => t P - tracePeriodZeta L (z P)) ?_
    intro P hp np ne nn
    obtain ⟨u,hu,hw⟩ := period P T hp ht
    have nz : P + T ≠ 0 := fun e => nn (eq_neg_of_add_eq_zero_left e)
    have hζ := shift _ (mem _ (by rw [nsmul_add,hp,ht,zero_add] : N • (P+T) = 0) nz) u
    rw [← hu] at hζ
    have hm : ℘[L] (z P) ≠ ℘[L] (z T) := by
      rw [(coords P hp np).1,(coords T ht nt).1]
      exact φ.injective.ne (sep P hp np ne nn)
    have hs := jetModelSlope_zeta L secant _ _ (mem P hp np) (mem T ht nt) hm
    rw [(coords P hp np).1,(coords T ht nt).1,(coords P hp np).2,(coords T ht nt).2] at hs
    rw [← hs]
    linear_combination hζ - hw
  have tel := trace_slope_telescope (fun P => B (r P)) R T N
    (fun j => (ψ (Y (R+j • T))-ψ (Y T))/(2*(ψ (X (R+j • T))-ψ (X T)))) ht (by
      intro j _
      obtain ⟨np,ne,nn,_⟩ := trace_slope_orbit_outside ht ho j
      have hp : N • (R+j • T) = 0 := by
        rw [nsmul_add,← mul_nsmul,Nat.mul_comm j N,mul_nsmul,ht,hr,nsmul_zero,add_zero]
      have ni : r (R+j • T) ≠ -r T := by
        intro he
        apply rn _ (by rw [nsmul_add,hp,ht,zero_add] : N • ((R+j • T)+T) = 0)
          (fun h => nn (eq_neg_of_add_eq_zero_left h))
        rw [ra _ _ hp ht,he,neg_add_cancel]
      have se := (trace_slope_coordinate D.toAffine (r T) _ (rn T ht nt) (rn _ hp np)
        (fun he => ne (ri _ _ hp ht he)) ni).symm
      obtain ⟨a,b,c,d,f,h₁,h₂,h₃,h₄⟩ := law _ _ (rk _ hp) (rk T ht) (rn _ hp np) (rn T ht nt) se
      rw [add_nsmul,one_nsmul,← add_assoc,ra _ _ hp ht,
        (rc _ hp np).1,(rc _ hp np).2,(rc T ht nt).1,(rc T ht nt).2]
      rw [← h₄]
      linear_combination h₃ - h₁ - h₂)
  rw [avg]
  simp only [map_div₀,map_sum,map_sub,map_mul,map_ofNat,map_natCast]
  rw [← tel,mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr pos.ne')]

#print axioms threeGridPlaceBetaN6
end Q484.ChartPhysical
