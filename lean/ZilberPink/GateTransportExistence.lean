import ZilberPink.GateTransportFrame

/-!
# The marked system and initial field can be chosen before any orbit hypothesis
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace ProjectiveModel.CurveProjection.Arithmetic

open RiemannCover ZilberPink.Arithmetic Trace

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {P : Finset ℂ} {G : M.CurveProjection P} (hG : G.Arithmetic) {x : X} (hx : M.AlgebraicPoint x)


open GaloisPacket Module
variable (V : Variation M r)

theorem exists_wordFrame (hr : 0 < r) : Nonempty (hG.WordFrame hx V) := by
  obtain ⟨B,hB,hbase⟩ := hG.exists_marked_field hx
  letI := hB
  classical
  let hs := G.smooth.smooth
  haveI := hG.compactSpace_galoisGroup hx
  obtain ⟨D⟩ := V.squareSpan_smooth hs x
  obtain ⟨C,i,hi₀,hi⟩ := D.exists_orderBasis_first hr
  obtain ⟨S,hS,hf⟩ := Group.fg_iff.mp (M.fundamental_fg hs (M.point x))
  let U := hf.toFinset
  have hu : Subgroup.closure (range (Subtype.val : U → M.Loops x)) = ⊤ := by simpa [U] using hS
  obtain ⟨T,N,v,hι,hu',hα,he,hord,hd,hχ,_,_⟩ := D.exists_rectangle_criterion C hi _ hu
    (hG.galoisAction hx) (hG.continuous_galoisAction_apply hx)
  rw [← he] at hχ
  have hc (a : M.Loops x) : Continuous (fun g => N.α g (N.ι a)) := by
    rw [hα]
    exact (hG.continuous_galoisAction hx).comp (f := fun g : hG.galoisGroup hx => (g,N.ι a))
      (continuous_id.prodMk continuous_const)
  have ho := (RiemannCover.isOpen_galoisGroup hG.punctures (hG.planePoint_algebraic hx)).isOpenMap_subtype_val
  obtain ⟨E,p,hE,hB,hep,hp,ha⟩ := N.exists_packet_substitution (hG.inclusion hx)
    (Subtype.val_injective.comp Subtype.val_injective) (continuous_subtype_val.comp continuous_subtype_val)
    hc (ho.comp (hG.isOpen_galoisGroup hx).isOpenMap_subtype_val) B
  letI := hE
  exact ⟨{
    D := D, B := C, U := U, T := T, N := N, first := he.symm ▸ hi₀, basis := he.symm ▸ hi,
    dense := hι, words := hu', action := hα, state := v, actual := hord,
    character := hχ, gram := hd, E := E, p := p, lifts := hep, index := hp,
    continuous := ha, curve := fun K hK => hbase K (hB.trans hK) }⟩


end ProjectiveModel.CurveProjection.Arithmetic

end
end ZilberPink.Coordinates
