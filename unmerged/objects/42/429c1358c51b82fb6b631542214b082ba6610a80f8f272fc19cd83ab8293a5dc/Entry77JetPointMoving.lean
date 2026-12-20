import Q484.Katz.Entry77JetPoint
import Q484.CrystalFull.JetSectionReceiving
namespace Q484.Katz
open Q484.Crystal Q484.Height.MarkedProjection Q484.CrystalFull Q484.Height
open scoped Classical
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
variable {L F K : Type} [Field L] [Field F] [NormedField K] [CharZero K] [Algebra L F] {d : ℕ}
    (σ : F →+* K) (v : Values (F:=F) Entry77Labels)
    (g₂ : Entry77Axes → L) (a : Fin d → Frame Entry77Labels L)

theorem entry77JetPoint_section (V : WeierstrassCurve K) (P : Fin 2 → V.toAffine.Point)
    (b : Fin 2 → K) (g : K) (ξ : Fin 2 → Fin d → Fin 2 → K)
    (hx : ∀ i, σ (v.W (some (),i)) = affineCoords V.toAffine (P i) false + V.b₂/12)
    (hy : ∀ i, σ (v.W' (some (),i)) = 2*affineCoords V.toAffine (P i) true +
      V.a₁*affineCoords V.toAffine (P i) false + V.a₃)
    (hb : ∀ i, σ (v.B (some (),i)) = b i)
    (hg : ∀ i, σ (algebraMap L F (g₂ (some (),i))) = g) :
    (fun t : Fin 2 × Fin 3 =>
      jetAtPoint ![σ (v.W (some (),t.1)),σ (v.W' (some (),t.1)),σ (v.B (some (),t.1))]
        (σ (algebraMap L F (g₂ (some (),t.1)))/2) (ξ t.1) t.2) =
    jetPointFamily (fun t : Fin 2 × Fin 3 =>
      jetSectionTriple V (P t.1) (b t.1) (RingHom.id K) t.2) (fun _ => g/2) ξ := by
  funext t
  simp only [jetPointFamily,jetSectionTriple,RingHom.id_apply,hx,hy,hb,hg]

theorem entry77JetPoint_moving (V : WeierstrassCurve K) (P : Fin 2 → V.toAffine.Point)
    (b : Fin 2 → K) (g : K) (ξ : Fin 2 → Fin d → Fin 2 → K)
    (hx : ∀ i, σ (v.W (some (),i)) = affineCoords V.toAffine (P i) false + V.b₂/12)
    (hy : ∀ i, σ (v.W' (some (),i)) = 2*affineCoords V.toAffine (P i) true +
      V.a₁*affineCoords V.toAffine (P i) false + V.a₃)
    (hb : ∀ i, σ (v.B (some (),i)) = b i)
    (hg : ∀ i, σ (algebraMap L F (g₂ (some (),i))) = g)
    (hξ : ∀ i j, ξ i j = ![σ (algebraMap L F ((a j).z (some (),i))),
      σ (algebraMap L F ((a j).t (some (),i)))]) :
    entry77MovingPoint (entry77JetSeries σ v g₂ a) =
    jetPointFamily (fun t : Fin 2 × Fin 3 =>
      jetSectionTriple V (P t.1) (b t.1) (RingHom.id K) t.2) (fun _ => g/2) ξ := by
  rw [← entry77JetPoint_section σ v g₂ V P b g ξ hx hy hb hg]
  rw [show ξ = _ from funext (fun i => funext (hξ i))]
  rfl
#print axioms entry77JetPoint_moving
end Q484.Katz
