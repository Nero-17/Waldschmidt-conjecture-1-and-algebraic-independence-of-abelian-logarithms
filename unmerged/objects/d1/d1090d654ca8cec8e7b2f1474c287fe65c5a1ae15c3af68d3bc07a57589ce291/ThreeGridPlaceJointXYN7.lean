import Q484.MixedSlots.ThreeGridPlaceXYN7
import Q484.MixedSlots.ThreeGridPlaceLabelsN7
namespace Q484.ChartPhysical
open Q484.Crystal Q484.CrystalFull Q484.Height
open scoped PeriodPair
set_option maxHeartbeats 1800000
variable {G F K k : Type} [AddCommGroup G] [Field F] [Field K] [CharZero K]
  [Field k] [DecidableEq k] [DecidableEq K] {N : ℕ}

theorem threeGridPlaceJointXYN7 (card : Nat.card {P : G // N • P = 0} = N^2)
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

    (g : G →+ E.toAffine.Point) (inj : Function.Injective g)
    (W : WeierstrassCurve F) (hE : W.map ψ = E)
    (x y : G → F)
    (norm : ∀ P, N • P = 0 → P ≠ 0 →
      X P = x P + W.b₂ / 12 ∧ Y P = 2*y P + W.a₁*x P + W.a₃)
    (raw : ∀ P, N • P = 0 → P ≠ 0 →
      ψ (x P) = affineCoords E.toAffine (g P) false ∧
      ψ (y P) = affineCoords E.toAffine (g P) true) :

    ∃ r : G → D.toAffine.Point, (∀ P, N • P = 0 → jetLabelPoint e (r P) = g P) ∧
    ψ β = B (r T) ∧
    (fun i => ψ ((![X T,Y T,β] : Fin 3 → F) i)) =
      ![affineCoords E.toAffine (g T) false + E.b₂/12,
        2*affineCoords E.toAffine (g T) true +
        E.a₁*affineCoords E.toAffine (g T) false + E.a₃, B (r T)] := by

  obtain ⟨r,ra,rk,rn,ri,back⟩ := threeGridPlaceLabelsN7 g inj e
  refine ⟨r,back,?_⟩
  have h := threeGridPlaceXYN7 card pos X Y T ht nt sep φ L secant z η shift add mem
    coords v hv β read ψ D E e B law r ra rk rn ri W hE x y norm (by
      intro P hp np
      rw [back P hp]
      exact raw P hp np)
  rw [back T ht] at h
  exact h
#print axioms threeGridPlaceJointXYN7
end Q484.ChartPhysical
