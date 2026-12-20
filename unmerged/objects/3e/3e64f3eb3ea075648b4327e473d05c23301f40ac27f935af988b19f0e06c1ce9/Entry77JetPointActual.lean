import Q484.Katz.Entry77JetPoint
namespace Q484.Katz
open Q484.Height.MarkedProjection Q484.HeightFull MvPolynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192
variable {L F K U : Type} [Field L] [Field F] [NormedField K] [CharZero K] [Algebra L F] {d : ℕ}
    (σ : F →+* K) (v : Values (F:=F) Entry77Labels)
    (g₂ : Entry77Axes → L) (a : Fin d → Frame Entry77Labels L)

theorem entry77JetSeries_axis (i : Entry77Axes) (r : Fin 3) :
    (entry77JetSeries σ v g₂ a ∘ entry77JetRename) ((),some (.inr (.inl (i,r)))) =
      entry77JetAxes σ v g₂ a i (entry77JetOrder r) := by
  rcases i with ⟨_|⟨⟩,i⟩ <;> rfl

theorem entry77JetSeries_initial {ok : Prop} (h : ok) (j : Entry77Vars) :
    MvPowerSeries.constantCoeff ((entry77JetSeries σ v g₂ a ∘ entry77JetRename) j) =
      σ (ratio (point ok v) j) := by
  rcases j with ⟨⟨⟩,_|(_|⟨i,r⟩|⟨⟨_,j⟩,_⟩)⟩
  · change MvPowerSeries.constantCoeff (1 : MvPowerSeries (Fin d) K) = _
    simp [ratio,denom,point,h]
  · change MvPowerSeries.constantCoeff (MvPowerSeries.C (σ v.X) +
        ∑ j, MvPowerSeries.C (σ (algebraMap L F (a j).scalar)) * MvPowerSeries.X j) = _
    simp [ratio,denom,point,h,coord]
  · rw [entry77JetSeries_axis]
    unfold entry77JetAxes
    rw [(Q484.CrystalFull.jetAtPoint_spec _ _ _).1]
    fin_cases r <;> simp [ratio,denom,point,h,coord,entry77JetOrder]
  · exact Empty.elim j

theorem entry77JetSeries_field (Y : ∀ i, Entry77Labels i → L) (l : Fin d) (j : Entry77Vars) :
    eval₂Hom (MvPowerSeries.C.comp (σ.comp (algebraMap L F)))
      (entry77JetSeries σ v g₂ a ∘ entry77JetRename) (frameManyW g₂ Y (a l) j) =
      MvPowerSeries.pderiv l ((entry77JetSeries σ v g₂ a ∘ entry77JetRename) j) := by
  rcases j with ⟨⟨⟩,_|(_|⟨i,r⟩|⟨⟨_,j⟩,_⟩)⟩
  · change _ = MvPowerSeries.pderiv l (1 : MvPowerSeries (Fin d) K)
    simp [frameManyW]
  · change _ = MvPowerSeries.pderiv l (MvPowerSeries.C (σ v.X) +
        ∑ j, MvPowerSeries.C (σ (algebraMap L F (a j).scalar)) * MvPowerSeries.X j)
    simp [frameManyW,map_sum,Derivation.leibniz,MvPowerSeries.pderiv_X,
      MvPowerSeries.pderiv_C,Pi.single_apply,smul_eq_mul]
  · have axes := Q484.CrystalFull.jetAtPoint_spec ![σ (v.W i),σ (v.W' i),σ (v.B i)]
      (σ (algebraMap L F (g₂ i))/2)
      (fun j => ![σ (algebraMap L F ((a j).z i)),σ (algebraMap L F ((a j).t i))])
    obtain ⟨dx,dy,db⟩ := axes.2
    have ax (s : Fin 3) : entry77JetSeries σ v g₂ a (entry77JetRename ((),some (.inr (.inl (i,s))))) = entry77JetAxes σ v g₂ a i (entry77JetOrder s) := entry77JetSeries_axis σ v g₂ a i s
    fin_cases r <;> simp [frameManyW,w,w',ax,entry77JetAxes,entry77JetOrder,
      dx,dy,db,map_ofNat,add_comm]
  · exact Empty.elim j

theorem entry77JetPoint_actual {ok : Prop} (h : ok) (Y : ∀ i, Entry77Labels i → L)
    (q : U → MvPolynomial Entry77Vars L) (u : U) (k : Fin d → ℕ) :
    σ (jetAtPoint (denom Entry77Labels) (fun i => frameManyW g₂ Y (a i)) q (point ok v) u k) =
    MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm k)
      (eval₂Hom (MvPowerSeries.C.comp (σ.comp (algebraMap L F)))
        (entry77JetSeries σ v g₂ a) (rename entry77JetRename (q u))) := by
  rw [eval₂Hom_rename]
  exact entry77JetPoint_eval _ _ _ _ σ _ ((valid ok v).mpr h)
    (entry77JetSeries_initial σ v g₂ a h) (entry77JetSeries_field σ v g₂ a Y) u k
#print axioms entry77JetPoint_actual
end
end Q484.Katz

