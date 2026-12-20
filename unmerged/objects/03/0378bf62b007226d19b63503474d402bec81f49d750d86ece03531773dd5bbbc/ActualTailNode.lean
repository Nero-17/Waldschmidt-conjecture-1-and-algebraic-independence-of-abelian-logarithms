import Q484.SignedFull.ActualTailWith
import Q484.HeightFull.ReceiveSignedSite
import Q484.Local.WholeDegree
import Q484.Tensor.Joint
import Q484.SignedFull.ActualTailTrimGeometry
import Q484.SignedFull.ActualTailTrimArch
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.ReceivingFull
open Q484.Main Q484.Division Q484.Readout Q484.Geometry Q484.Arch Q484.Spread Q484.TangentBase
open Q484.Local Q484.Smooth MvPolynomial
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false


open Q484.Mixed Q484.General

open Q484.HeightGrid Q484.Crystal Q484.Arch
set_option maxHeartbeats 8500000
open Q484.Tensor Q484.Spectral Q484.MovingCompare Q484.Criterion NumberField IsDedekindDomain
open scoped Fin.CommRing NumberField
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384
set_option maxHeartbeats 18000000
theorem actual_tail_with_node {I V F W S : Type} [Field F] [Fintype V] [DecidableEq V] [NumberField F]
    {d : ℕ} (J : ℕ)
    [DecidableEq I] [Fintype I] (K : W → Type) [∀ w, NormedField (K w)]
    (σ : ∀ w, F →+* K w)
    {I₀ J₀ : Type} (row col : J₀ → I₀) (scale : ℕ) (idx : V → Option (MarkIndex I₀ J₀))
    (x : ∀ w, MarkParam I₀ J₀ → K w) (shift : W → Equiv.Perm I)
    (poly : S → I → (Fin d → ℕ) → MvPolynomial V F)
    (a : S → I → (Fin d → ℕ) → F) (sample : Finset I) (q B c deleted : ℕ)
    (R Hbudget A aMax M P : ℝ)
    (extra : Matrix (JetIndex d J × I) (JetIndex d J × I) F →
      (W → Matrix (JetIndex d J × I) (JetIndex d J × I) F) →
      (W → S → Matrix (JetIndex d J × I) (JetIndex d J × I) F) → Prop)
    (degree : ℕ) (hdeg : ∀ u y k, (∑ t, k t) ≤ J → (poly u y k).totalDegree ≤ degree)
    (result : ActualTailTrimWith J K σ row col scale idx x shift poly a sample q B c deleted R Hbudget A aMax M P extra) :
    let Y := JetIndex d J × I
    let op := fun v u => waveShear (productPerm d J (shift v)) (productJet J (poly u))
    let e := ⌈M / (Real.log q / Real.log 2)⌉₊
    let m := 2 * e + ⌈40 * P / (Real.log q / Real.log 2)⌉₊ + 1
    let cost := (2:ℝ)^aMax + c * (((sample.card:ℝ)+1)^c * ((2:ℝ)^aMax * ((sample.card:ℝ)+1)^c + 1)) +
        (Fintype.card Y : ℝ) * (Real.exp (ballThreshold F) * (q:ℝ)^m / (q:ℝ)^e)^2
    ActualTailTrimWith J K σ row col scale idx x shift poly a sample q B c deleted R Hbudget A aMax M P
      (fun U corr lift => extra U corr lift ∧
        ∀ v (τ : F →+* ℂ) (L : ℕ) (i : MarkParam I₀ J₀ → Fin L) (bound : ℝ),
        ((degree:ℝ)+1)^Fintype.card V * (cost *
          ((((1 + scale*(L+L*L+L*L) : ℕ):ℝ)^degree)^Fintype.card V)) ≤ bound →
        ∀ u (j : Y × Y), j ∈ Finset.univ →
          ‖τ (eval (fun b => gridNode F (i b)) (chartSubstitution row col scale idx
            ((op v u * (corr v).map (C : F →+* MvPolynomial V F) + (lift v u).map C :
               Matrix Y Y (MvPolynomial V F)) j.1 j.2)))‖ ≤ bound) := by
  intro Y op e m cost
  obtain ⟨T,hT,ht,U,Z,hz,hu,hd,hc,lift,archU,archT,archL,archR,den,env,rk,envU,envL,rank,ext,pair⟩ := result
  refine ⟨T,hT,ht,U,Z,hz,hu,hd,hc,lift,archU,archT,archL,archR,den,env,rk,envU,envL,rank,⟨ext,?_⟩,pair⟩
  intro v τ L i bound hbound u j _
  rw [signedSite_eval]
  have hx (b : V) : |(signedSite row col scale idx i b : ℝ)| ≤
      ((1 + scale*(L+L*L+L*L) : ℕ):ℝ) := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs]
    exact Nat.cast_le.mpr ((signedSite_size row col scale idx i b).trans (Nat.le_add_left _ _))
  have ho (a b : Y) : (op v u a b).totalDegree ≤ degree :=
    productJet_degree (J := J) (poly u) degree (hdeg u) (productPerm d J (shift v) a)
      (productPerm d J (shift v) b)
  exact (sample_joint_arch τ _ (signedSite row col scale idx i)
    (show 0 ≤ cost by unfold cost; positivity) (by simp; positivity) hx
    (fun t _ => archR v τ u j.1 j.2 t)
    (wholeDegree (op v u) _ (lift v u) ho j.1 j.2)).trans hbound

end Q484.ReceivingFull


