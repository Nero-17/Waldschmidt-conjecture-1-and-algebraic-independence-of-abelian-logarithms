import Q484.HeightFull.HJetDerivation
import Q484.HeightComplex.FrameDerivation
namespace Q484.Height.MarkedProjection
open Q484.HeightGrid MvPolynomial
noncomputable section
open scoped Classical
variable {I F L : Type} {K : I → Type} [Field F] [NormedField L] [Algebra F L]
    [Fintype I] [∀ i, Fintype (K i)]

theorem frame_hjet {d : ℕ} (g : F) (Y : ∀ i, K i → F) (a : Fin d → Frame K F)
    (j : Fin d) (i : I) (hz : (a j).z i = 1) (ht : (a j).t i = 0)
    (v : Unit × P K → L) :
    let J := physicalJet (fun k => frameW g Y (a k)) j v
    HJet (J (w K i)) (J (w' K i)) (J (b K i)) (algebraMap F L g) := by
  apply physical_hjet
  · simp [frameW,w,hz]
  · simp [frameW,w',hz,pow_two,map_ofNat]
  · simp [frameW,b,hz,ht]

def zFrame (K : I → Type) (F : Type) [Field F] (i : I) : Frame K F :=
  ⟨0,fun j => if j = i then 1 else 0,fun _ => 0,fun _ _ => 0⟩

def zJet (g : F) (Y : ∀ i, K i → F) (i : I) (v : Unit × P K → L) :=
  physicalJet (fun _ : Fin 1 => frameW g Y (zFrame K F i)) 0 v

theorem zJet_hjet (g : F) (Y : ∀ i, K i → F) (i : I) (v : Unit × P K → L) :
    HJet (zJet g Y i v (w K i)) (zJet g Y i v (w' K i)) (zJet g Y i v (b K i))
      (algebraMap F L g) :=
  frame_hjet g Y (fun _ : Fin 1 => zFrame K F i) 0 i (by simp [zFrame]) rfl v

theorem zJet_initial (g : F) (Y : ∀ i, K i → F) (i : I) {ok : Prop}
    (a : Values (F := L) K) (h : ∀ t, point ok a t (denom K t) ≠ 0) :
    let J := zJet g Y i (ratio (point ok a))
    J (w K i) 0 = a.W i ∧ J (w' K i) 0 = a.W' i ∧ J (b K i) 0 = a.B i := by
  obtain ⟨_,hb,hw,hw',_⟩ := generators a h
  simp only [zJet,physicalJet_zero]
  exact ⟨hw i,hw' i,hb i⟩

end
end Q484.Height.MarkedProjection
