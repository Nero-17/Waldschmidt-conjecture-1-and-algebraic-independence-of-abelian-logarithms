import Q484.HeightFull.ProjectiveRatioRows
import Q484.AddChange.Union

namespace Q484.HeightFull
open Q484.Local Q484.AddChange Q484.Height.MarkedProjection
open scoped Classical
set_option maxHeartbeats 2400000
variable {F I : Type} [Field F] [NumberField F] {K : I → Type}

theorem markedRatioRows {ok : Prop} (a : Values (F:=F) K) (H : ℝ) (hH : 0 ≤ H)
    (hx : ok → jointEnvelope (fun z => a.X = z) H)
    (hb : ok → jointEnvelope (fun z => ∃ i, a.B i = z) H)
    (hw : ok → jointEnvelope (fun z => ∃ i, a.W i = z) H)
    (hw' : ok → jointEnvelope (fun z => ∃ i, a.W' i = z) H)
    (hu : ok → jointEnvelope (fun z => ∃ i j, (a.W i - a.U i j)⁻¹ = z) H)
    (hy : ok → jointEnvelope (fun z => ∃ i j, a.Y i j = z) H)
    (hy' : ok → jointEnvelope (fun z => ∃ i j, (a.Y i j)⁻¹ = z) H) :
    jointEnvelope (K:=F) (fun z => ∃ j : Unit × P K,
      point ok a j.1 j.2 / point ok a j.1 (denom K j.1) = z) (7 * H) := by
  by_cases h : ok
  · let fam : Fin 7 → F → Prop := ![fun z => a.X = z, fun z => ∃ i, a.B i = z,
      fun z => ∃ i, a.W i = z, fun z => ∃ i, a.W' i = z,
      fun z => ∃ i j, (a.W i - a.U i j)⁻¹ = z,
      fun z => ∃ i j, a.Y i j = z, fun z => ∃ i j, (a.Y i j)⁻¹ = z]
    have hcom : ∀ s, jointEnvelope (fam s) H := by
      intro s
      fin_cases s
      · exact hx h
      · exact hb h
      · exact hw h
      · exact hw' h
      · exact hu h
      · exact hy h
      · exact hy' h
    obtain ⟨f,r,hf,hr,fin,inf,cost⟩ := jointEnvelope_union hcom Finset.univ
    have incl : ∀ z, (∃ j : Unit × P K, point ok a j.1 j.2 / point ok a j.1 (denom K j.1) = z) →
        z = 1 ∨ ∃ i ∈ (Finset.univ : Finset (Fin 7)), fam i z := by
      rintro z ⟨⟨_,j⟩,rfl⟩
      cases j with
      | none => left; simp [point,denom,h]
      | some i =>
        right
        simp only [point,denom,if_pos h,div_one]
        rcases i with _|⟨i,l⟩|⟨⟨i,j⟩,l⟩
        · exact ⟨0,Finset.mem_univ _,rfl⟩
        · fin_cases l
          · exact ⟨1,Finset.mem_univ _,i,rfl⟩
          · exact ⟨2,Finset.mem_univ _,i,rfl⟩
          · exact ⟨3,Finset.mem_univ _,i,rfl⟩
        · fin_cases l
          · exact ⟨4,Finset.mem_univ _,i,j,rfl⟩
          · exact ⟨5,Finset.mem_univ _,i,j,rfl⟩
          · exact ⟨6,Finset.mem_univ _,i,j,rfl⟩
    refine ⟨f,r,hf,hr,?_,?_,fun s => by simpa using cost s⟩
    · intro v z hz
      rcases incl z hz with rfl|hh
      · simpa using Real.one_le_exp_iff.mpr (hf v)
      exact fin v z hh
    · intro v z hz
      rcases incl z hz with rfl|hh
      · simpa using Real.one_le_exp_iff.mpr (hr v)
      exact inf v z hh
  · refine ⟨fun _ => 0,fun _ => 0,fun _ => le_rfl,fun _ => le_rfl,?_,?_,?_⟩
    · rintro v z ⟨j,rfl⟩
      simp [denom,point,h]
    · rintro v z ⟨j,rfl⟩
      simp [denom,point,h]
    · intro s
      simpa [coefficientCost] using (show 0 ≤ 7*H by positivity)

#print axioms markedRatioRows
end Q484.HeightFull
