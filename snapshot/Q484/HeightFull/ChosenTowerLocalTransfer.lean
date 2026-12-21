import Q484.HeightFull.ChosenTowerLocal
open Q484.Upper Q484.Height
open scoped Classical
namespace Q484.Signed.Direct
open Q484.HeightDisk MvPolynomial Q484.Crystal Q484.CrystalFull Q484.HeightGrid
open Q484.Readout Q484.Height.MarkedProjection Q484.Division Q484.Local
open NumberField IsDedekindDomain Filter Q484.Scales
open scoped NumberField
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 4800000
theorem chosenTowerLocalTransfer {I F B K : Type} [LinearOrder I] [Fintype I] [Field F] [CharZero F]
    [AddCommGroup B] [NontriviallyNormedField K] [CharZero K] [CompleteSpace K] [IsUltrametricDist K]
    {d N : ℕ} [NeZero N] [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (e : Fin d ≃ Col I (PairIndex I))
    (lab : killedBy N B ≃+ ZMod N × ZMod N) (coordinates : B → Fin 3 → F)
    (roots : ZMod N ≃+ killedBy N (Additive Fˣ))
    (σ : F →+* K) (n : ℕ) (z : MarkParam I (PairIndex I) → K)
    (g : F) (series : PowerSeries F) (c t : I → F)
    (ok : (Fin d → ZMod N) → Prop)
    (values : (Fin d → ZMod N) → I → Fin 3 → F)
    (tor : (Fin d → ZMod N) → PairIndex I → Bool → F)
    {C : Type} [AddCommGroup C] (lab' : killedBy N C ≃+ ZMod N × ZMod N)
    (coord' : C → Fin 3 → F) (φ : B →+ C)
    (hl : ∀ a, φ (lab.symm a).val = (lab'.symm a).val)
    (hb : ∀ (w : Multiplicative (Fin d → ZMod N)) (i : I),
      φ (chosenManyGeneratorBase (fun _ : PsiAxis I => lab) (w.toAdd ∘ e.symm) (.inl i)) =
        chosenManyGeneratorBase (fun _ : PsiAxis I => lab') (w.toAdd ∘ e.symm) (.inl i))
    (hx : ∀ w : Multiplicative (Fin d → ZMod N),
      chosenManyGeneratorPoint e (fun _ : PsiAxis I => lab) (fun _ => coordinates)
        (fun a => ((roots a).val.toMul : F)) w =
      chosenManyGeneratorPoint e (fun _ : PsiAxis I => lab') (fun _ => coord')
        (fun a => ((roots a).val.toMul : F)) w)
    (h : chosenTowerLocal p e lab' coord' roots σ n z g series c t ok values tor) :
    chosenTowerLocal p e lab coordinates roots σ n z g series c t ok values tor := by
  intro goal use
  refine h goal ?_
  intro G₀ _ gamma hg R Q hQ basis H _ proj ι ht hinj hcard hR rho valH laws axlaw invariant rr hq hgamma nz htor geom
  refine use gamma hg R Q hQ basis proj (fun i => (ι i).comp φ) ?_ ?_ hcard hR rho valH laws axlaw invariant rr ?_ hgamma nz htor ?_
  · intro a i
    exact (ht a i).trans (congrArg (ι i) (hl (a.1 i)).symm)
  · intro i a b he
    have eq (v : killedBy N B) : φ v.val = (lab'.symm (lab v)).val := by
      simpa only [AddEquiv.symm_apply_apply] using hl (lab v)
    change ι i (φ a.val) = ι i (φ b.val) at he
    rw [eq a,eq b] at he
    exact lab.injective (lab'.symm.injective (hinj i he))
  · intro i
    exact (hq i).trans (congrArg (ι i) (hl (rr i)).symm)
  · intro shift scalar he y hy
    have ht' := geom shift scalar (fun a i => (he a i).trans (congrArg (ι i) (hb (shift a) i))) y hy
    dsimp only
    rw [hx (shift y)]
    exact ht'
#print axioms chosenTowerLocalTransfer
end Q484.Signed.Direct
