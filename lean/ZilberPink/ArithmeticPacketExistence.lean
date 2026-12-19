import ZilberPink.ArithmeticPacketTest

/-!
# Infinite orbit forces a discrepancy over a fixed initial number field
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace ProjectiveModel.CurveProjection.Arithmetic

open RiemannCover ZilberPink.Arithmetic Trace

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {P : Finset ℂ} {G : M.CurveProjection P} (hG : G.Arithmetic) {x : X} (hx : M.AlgebraicPoint x)

open GaloisPacket
variable (V : Variation M r) (l : Ultrafilter ℝ)

theorem exists_discrepancy (hl : (l : Filter ℝ) ≤ atTop) (hr : 0 < r) (hi : ¬ hG.FiniteTrace hx V) :
    Nonempty (hG.Discrepancy hx V l) := by
  obtain ⟨B,hB,hbase⟩ := hG.exists_marked_field hx
  letI := hB
  obtain ⟨U,T,d,N,v,E,p,hb,hι,hu,hα,hχ,hd,hE,hbe,hp,hf,ha,_⟩ := hG.packets_of_infinite_trace hx V hr B hi
  letI := hE
  have ht : ¬ (range (fun g : hG.galoisGroup hx => coefficient v.full N.e ∘ N.α g⁻¹)).Finite := by
    rw [hα,hχ,← finite_matrixOrbit_iff]
    exact hi
  let b := U.card*d^2 + d
  let θ := 1/(2*(b:ℝ)+1)
  have hθ : 0 < θ := by unfold θ; positivity
  have he : 2*(b:ℝ)*θ < 1 := by
    rw [show 2*(b:ℝ)*θ = 2*b/(2*b+1) by unfold θ; ring]
    exact (div_lt_one (by positivity)).mpr (lt_add_one _)
  obtain ⟨a⟩ := N.exists_pairSequence p v θ l hf ha hd ht hθ
    (by simpa only [Fintype.card_fin,Fintype.card_coe] using he) hl
  have hh : E.fixingSubgroup ≤ RiemannCover.galoisGroup (G.planePoint x) := by
    intro g hg
    have he' : (p ⟨g,hg⟩).val.val.val = g := hp ⟨g,hg⟩
    exact he' ▸ (p ⟨g,hg⟩).val.val.property
  choose L hL hD hJ using fun k =>
    hG.packet_kernel_cover hx N p hα hp (a.K k) (hbase (a.K k).K (hbe.trans (a.K k).base))
  exact ⟨{
    U := U, T := T, d := d, bound := hb, N := N, dense := hι, words := hu, action := hα,
    state := v, character := hχ, gram := hd, E := E, p := p, lifts := hp, θ := θ, positive := hθ, short := he,
    pair := a, curve := hbase E hbe hh, cover := L, realizes := hL, equations := hD, graph := hJ }⟩

end ProjectiveModel.CurveProjection.Arithmetic

end
end ZilberPink.Coordinates
