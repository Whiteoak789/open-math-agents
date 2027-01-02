import OMAReductions.R_opg_mapping_planar_graphs_to_odd_cycles_R2_H2_R1_H1_R1_H2_R1

-- Step opg-mapping-planar-graphs-to-odd-cycles.R2.H2.R1.H1.R1.H2.R1.H2: hypothesis H2 of reduction opg-mapping-planar-graphs-to-odd-cycles.R2.H2.R1.H1.R1.H2.R1
-- Credit: @dtanders
-- Vacuous: the lower and upper bounds this step places on one natural-number variable contradict each other.

theorem OMA.solution : OMA.R_opg_mapping_planar_graphs_to_odd_cycles_R2_H2_R1_H1_R1_H2_R1.H2 := by
  delta OMA.R_opg_mapping_planar_graphs_to_odd_cycles_R2_H2_R1_H1_R1_H2_R1.H2
  intros
  omega
