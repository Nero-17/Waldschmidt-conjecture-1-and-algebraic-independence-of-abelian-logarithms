import Q484.SignedFull.MarkedFamilyChunks
import Q484.SignedFull.CommonTileDimensions

namespace Q484.Criterion
open Q484.General Q484.Compression Q484.Tensor Q484.Spectral Q484.Smooth Matrix
variable {H I : Type} [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]
    {h m N s copies digits width H₀ : ℕ} {cap budget tol : ℝ}
    {sample : Matrix (sliceWords m s × sliceEndpoint h m N s) (sliceEndpoint h m N s) ℂ}

theorem RegisterModel.cm_specific {C R width' : ℕ}
    (reg : RegisterModel H I h m N s copies digits width cap budget tol sample)
    (hh : Fintype.card H = H₀)
    (hshape : ∃ chunks : ℕ, 0 < chunks ∧ copies * chunks ≤ C ∧ Fintype.card I ≤ chunks * R)
    (hw : width ≤ width') (hcap : 2 / (2 : ℝ)^digits ≤ cap) (hb : 0 ≤ budget) :
    RegisterModel (Fin H₀) (Fin R) h m N s C digits width' cap budget tol sample := by
  obtain ⟨chunks,_,hc,hi⟩ := hshape
  have r := reg.cm_chunks (chunks := chunks) (rep := R) hi hcap hb
  have p := r.cm_pad (Function.Embedding.refl H) (Function.Embedding.refl (Fin R))
    (Fin.castLEEmb hc) hw hcap hb
  exact p.cm_reindex (Fintype.equivFinOfCardEq hh).symm (Equiv.refl _) le_rfl

theorem RegisterModel.cm_fin
    (reg : RegisterModel H I h m N s copies digits width cap budget tol sample)
    (hh : Fintype.card H = H₀) :
    RegisterModel (Fin H₀) (Fin (Fintype.card I)) h m N s copies digits width cap budget tol sample :=
  reg.cm_reindex (Fintype.equivFinOfCardEq hh).symm (Fintype.equivFin I).symm le_rfl
end Q484.Criterion

namespace Q484.Signed
open Q484.General Q484.Compression Q484.Tensor Q484.Spectral Q484.Smooth Q484.Criterion Matrix Real

theorem commonRegisterFamily {ι : Type*} [Nonempty ι]
    {h m N s H₀ digits width u volume₀ : ℕ} {cap budget tol L S : ℝ}
    (sample : ι → Matrix (sliceWords m s × sliceEndpoint h m N s) (sliceEndpoint h m N s) ℂ)
    (hu : 40 ≤ u) (hh : 0 < H₀) (hcap : 2 / (2 : ℝ)^digits ≤ cap) (hbudget : 0 ≤ budget)
    (hreg : ∀ i, ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ volume₀ ≤ a*b ∧
      logb 2 ((a:ℝ)*b*H₀) ≤ L+1/(u:ℝ)^205 ∧
      1000*logb 2 u ≤ S-logb 2 a-2*logb 2 H₀ ∧ u^1000 ≤ b ∧
      RegisterModel (Fin H₀) (Fin b) h m N s a digits width cap budget tol (sample i)) :
    ∃ C R : ℕ, 0 < C ∧ 0 < R ∧ volume₀ ≤ C*R ∧
      logb 2 ((C:ℝ)*R*H₀) ≤ L+1/(u:ℝ)^201 ∧
      7+600*logb 2 u ≤ S-logb 2 C-2*logb 2 H₀ ∧
      ∀ i, RegisterModel (Fin H₀) (Fin R) h m N s C digits width cap budget tol (sample i) := by
  choose a b ha hb hlo hv hg hi reg using hreg
  obtain ⟨C,R,hc,hr,hvol,hgap,hshape⟩ := commonTileDimensions a b hu hh ha hb hv hg hi
  obtain ⟨j⟩ := ‹Nonempty ι›
  refine ⟨C,R,hc,hr,(hlo j).trans (hshape j).1,hvol,hgap,fun i => ?_⟩
  exact (reg i).cm_specific (Fintype.card_fin _) (by simpa using (hshape i).2)
    le_rfl hcap hbudget

end Q484.Signed
