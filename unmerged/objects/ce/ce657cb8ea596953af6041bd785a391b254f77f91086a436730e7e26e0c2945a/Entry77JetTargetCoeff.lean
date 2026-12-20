import Q484.Katz.Entry77JetTargetField

namespace Q484.Katz
open Q484.Height.MarkedProjection Q484.HeightFull MvPolynomial Matrix
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 8192
variable {F K L : Type} [Field F] [NormedField K] [CharZero K] [Field L] [Algebra L F] {d : ℕ}
    (σ : F →+* K) (v : Values (F:=F) Entry77Labels)
    (g₂ : Entry77Axes → L) (a : Fin d → Frame Entry77Labels L) (B : Matrix (Fin 2) (Fin 2) K)

def entry77JetVelocityAt (i : Entry77Axes) (j : Fin d) : Fin 2 → K :=
  let u := ![σ (algebraMap L F ((a j).z i)),σ (algebraMap L F ((a j).t i))]
  match i.1 with
  | none => u
  | some _ => B *ᵥ u

theorem entry77JetTarget_slot (i : Entry77Axes) (r : Fin 3) :
    entry77JetTargetSeries σ v g₂ a B (entry77JetSlot i r) =
      Q484.CrystalFull.jetAtPoint ![σ (v.W i),σ (v.W' i),σ (v.B i)]
        (σ (algebraMap L F (g₂ i))/2) (entry77JetVelocityAt σ a B i) r := by
  rcases i with ⟨_|⟨⟩,i⟩ <;> fin_cases r <;> rfl

theorem entry77JetTarget_field :
    let x := Sum.elim (entry77JetTargetSeries σ v g₂ a B)
      (fun ij : Fin 2 × Fin 2 => MvPowerSeries.C (B ij.1 ij.2))
    ∀ j t, aeval x (MvPolynomial.map σ (entry77JetTargetField g₂ a j t)) =
      MvPowerSeries.pderiv j (x t) := by
  intro x j t
  have hc (b : K) : algebraMap K (MvPowerSeries (Fin d) K) b = MvPowerSeries.C b := rfl
  have hv (i : Entry77Axes) (b : Fin 2) :
      aeval x (MvPolynomial.map σ (entry77JetVelocity (a j) i b)) =
        MvPowerSeries.C (entry77JetVelocityAt σ a B i j b) := by
    rcases i with ⟨_|⟨⟩,i⟩
    · fin_cases b <;> simp [entry77JetVelocity,entry77JetVelocityAt,hc,aeval_C]
    · fin_cases b <;> simp [entry77JetVelocity,entry77JetVelocityAt,hc,aeval_C,mulVec,dotProduct,
        Fin.sum_univ_two,x]
  rcases t with ⟨⟨⟩,_|(_|⟨i,r⟩|⟨⟨_,j⟩,_⟩)⟩ | k
  · simp [entry77JetTargetField,x,entry77JetTargetSeries,entry77JetSeries]
  · simp [entry77JetTargetField,x,entry77JetTargetSeries,entry77JetSeries,aeval_C,hc,
      map_sum,Derivation.leibniz,MvPowerSeries.pderiv_X,MvPowerSeries.pderiv_C,
      Pi.single_apply,smul_eq_mul]
  · let s := match i.1 with | none => entry77JetOrder r | some _ => r
    have hs : ((),some (.inr (.inl (i,r)))) = entry77JetSlot i s := by
      rcases i with ⟨_|⟨⟩,i⟩ <;> fin_cases r <;> rfl
    have hx (t : Fin 3) : x (.inl (entry77JetSlot i t)) =
        Q484.CrystalFull.jetAtPoint ![σ (v.W i),σ (v.W' i),σ (v.B i)]
          (σ (algebraMap L F (g₂ i))/2) (entry77JetVelocityAt σ a B i) t :=
      entry77JetTarget_slot σ v g₂ a B i t
    have axes := (Q484.CrystalFull.jetAtPoint_spec ![σ (v.W i),σ (v.W' i),σ (v.B i)]
      (σ (algebraMap L F (g₂ i))/2) (entry77JetVelocityAt σ a B i)).2
    conv_rhs => rw [hs,hx]
    let w := fun t => X (Sum.inl (entry77JetSlot i t) : Entry77Aug) (R:=F)
    let u := entry77JetVelocity (F:=F) (a j) i
    change aeval x (MvPolynomial.map σ (if s = 0 then w 1 * u 0
      else if s = 1 then (6 * w 0 ^ 2 - C (algebraMap L F (g₂ i)/2)) * u 0
      else w 0 * u 0 + u 1)) = _
    generalize s = b
    fin_cases b <;> simp [w,u,hv,aeval_C,hc,hx,axes.1,axes.2.1,axes.2.2,map_ofNat]
  · exact Empty.elim j
  · simp [entry77JetTargetField,x,MvPowerSeries.pderiv_C]

theorem entry77JetTarget_coeff (q : MvPolynomial Entry77Vars F) (k : Fin d → ℕ) :
    MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm k)
      (eval₂Hom (MvPowerSeries.C.comp σ) (entry77JetTargetSeries σ v g₂ a B) q) =
      eval₂Hom σ (fun ij => B ij.1 ij.2) (entry77JetTargetPoly v g₂ a q k) :=
  entry77JetPolynomial_coeff σ _ _ _ _ (entry77JetTarget_initial σ v g₂ a B)
    (entry77JetTarget_field σ v g₂ a B) q k

#print axioms entry77JetTarget_coeff
end
end Q484.Katz
