import Q484.Criterion.RegisterModel
import Q484.Spectral.ReindexGauge

namespace Q484.Criterion
open Q484.General Q484.Compression Q484.Tensor Q484.Spectral Q484.Smooth Matrix
variable {Core Rep H I : Type} [Fintype Rep] [DecidableEq Rep] [Fintype Core] [DecidableEq Core]
    [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]
    {h m N s copies digits width : ℕ} {cap budget tol : ℝ}
    {sample : Matrix (sliceWords m s × sliceEndpoint h m N s) (sliceEndpoint h m N s) ℂ}

set_option maxHeartbeats 2000000 in
theorem RegisterModel.cm_reindex
    (reg : RegisterModel H I h m N s copies digits width cap budget tol sample)
    (eh : Core ≃ H) (ei : Rep ≃ I) {width' : ℕ} (hw : width ≤ width') :
    RegisterModel Core Rep h m N s copies digits width' cap budget tol sample := by
  obtain ⟨blocks,change,right,left,model,h₁,h₂,h₃,h₄,h₅,he,hm⟩ := reg
  let e := Equiv.prodCongr (Equiv.refl (Fin copies)) (Equiv.prodCongr ei eh)
  let c := fun j b k => (blocks j b k).submatrix eh eh
  refine ⟨c,fun j b => (change j b).submatrix e e,right.submatrix e id,left.submatrix id e,
    model,fun j b k i l => h₁ j b k (eh i) (eh l),
    fun j b => (Matrix.rank_submatrix_le _ _ _).trans ((h₂ j b).trans hw),
    fun j b i l => h₃ j b (e i) (e l),fun i l => h₄ (e i) l,fun i l => h₅ i (e l),he,?_⟩
  have hblock (j : ℕ) (b : Fin 2) :
      (assignedBlocks (repeatedInput I (blocks j b)) + change j b).submatrix e e =
        assignedBlocks (repeatedInput Rep (c j b)) + (change j b).submatrix e e := by
    ext ⟨a,i,k⟩ ⟨a',i',k'⟩ : 1
    simp [e,c,assignedBlocks,repeatedInput,Matrix.kroneckerMap_apply,Matrix.one_apply]
  intro u
  rw [← hm u,gaugeEndpoints_reindex e]
  simp only [hblock]
end Q484.Criterion
