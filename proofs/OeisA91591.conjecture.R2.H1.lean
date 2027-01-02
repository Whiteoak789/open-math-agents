import OMAReductions.R_OeisA91591_conjecture_R2
import Mathlib.Tactic.NormNum.Prime

open Finset

namespace OMA.Helpers.A91591

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem band0 (n : ℕ) (hlo : 122 < n) (hhi : n ≤ 242) :
    ∃ p ∈ Ioo (n ^ 2) ((n + 1) ^ 2), p.Prime ∧ (p + 2).Prime ∧ p + 2 < (n + 1) ^ 2 := by
  interval_cases n
  · refine ⟨15137, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨15581, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨15641, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨15887, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨16139, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨16451, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨16649, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨16901, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨17189, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨17489, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨17747, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨17957, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨18251, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨18521, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨18911, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨19079, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨19379, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨19697, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨19889, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨20231, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨20477, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨20747, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨21059, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨21317, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨21611, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨22037, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨22271, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨22541, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨22859, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨23201, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨23537, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨23741, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨24107, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨24371, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨24917, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨24977, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨25301, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨25601, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨25931, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨26249, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨26681, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨26951, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨27239, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨27581, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨27917, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨28277, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨28571, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨29021, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨29387, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨29669, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨30011, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨30389, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨30839, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨31079, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨31391, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨31721, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨32057, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨32411, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨32801, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨33149, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨33587, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨34031, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨34259, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨34649, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨35051, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨35447, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨35729, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨36107, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨36527, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨36899, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨37307, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨37691, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨38237, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨38447, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨38921, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨39227, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨39827, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨40037, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨40427, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨40847, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨41231, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨41759, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨42071, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨42461, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨42899, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨43319, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨43781, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨44129, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨44531, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨45119, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨45587, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨45821, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨46271, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨46679, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨47147, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨47657, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨48119, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨48407, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨48857, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨49331, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨49739, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨50261, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨50891, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨51131, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨51719, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨52067, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨52541, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨52901, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨53549, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨53897, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨54401, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨54917, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨55331, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨55817, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨56207, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨56711, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨57191, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨57791, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨58109, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨58601, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem band1 (n : ℕ) (hlo : 242 < n) (hhi : n ≤ 362) :
    ∃ p ∈ Ioo (n ^ 2) ((n + 1) ^ 2), p.Prime ∧ (p + 2).Prime ∧ p + 2 < (n + 1) ^ 2 := by
  interval_cases n
  · refine ⟨59051, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨59627, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨60089, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨60647, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨61151, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨61559, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨62129, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨62927, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨63029, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨63587, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨64151, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨64577, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨65027, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨65537, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨66107, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨66569, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨67139, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨67757, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨68207, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨68711, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨69191, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨69737, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨70379, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨70841, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨71327, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨71879, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨72467, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨73037, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨73607, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨74099, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨74609, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨75167, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨75707, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨76259, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨76829, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨77417, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨78137, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨78437, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨78977, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨79559, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨80147, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨80669, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨81281, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨81899, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨82469, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨83219, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨83561, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨84179, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨84809, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨85331, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨85931, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨86531, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨87119, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨87629, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨88259, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨88811, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨89519, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨90017, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨90617, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨91367, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨91811, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨92459, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨93131, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨93701, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨94307, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨94949, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨95789, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨96179, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨96737, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨97367, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨98009, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨98639, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨99257, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨99989, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨100517, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨101159, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨101837, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨102407, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨103067, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨103811, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨104381, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨105227, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨105767, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨106277, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨106961, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨107717, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨108287, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨108947, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨109619, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨110321, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨110921, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨111731, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨112247, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨112919, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨113621, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨114599, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨115019, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨115601, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨116531, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨117041, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨117671, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨118409, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨119087, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨119771, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨120689, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨121169, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨121949, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨122501, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨123377, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨124121, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨124769, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨125507, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨126227, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨126857, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨127607, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨128201, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨128939, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨129629, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨130367, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨131111, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem band2 (n : ℕ) (hlo : 362 < n) (hhi : n ≤ 482) :
    ∃ p ∈ Ioo (n ^ 2) ((n + 1) ^ 2), p.Prime ∧ (p + 2).Prime ∧ p + 2 < (n + 1) ^ 2 := by
  interval_cases n
  · refine ⟨131777, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨132527, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨133277, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨133979, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨134837, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨135431, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨136397, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨136949, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨137867, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨138401, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨139199, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨139967, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨140627, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨141497, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨142157, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨142979, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨143651, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨144407, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨145511, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨145931, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨146891, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨147671, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨148301, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨149057, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨149837, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨150587, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨151337, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨152417, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨152897, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨153887, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨154571, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨155381, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨156059, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨156899, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨157637, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨158747, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨159347, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨160031, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨160877, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨161639, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨162527, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨163307, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨164147, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨164837, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨165701, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨166601, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨167309, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨168449, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨169007, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨169751, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨170759, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨171401, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨172421, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨173189, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨174017, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨174761, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨175631, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨176417, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨177431, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨178091, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨178931, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨179819, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨180749, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨181499, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨182339, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨183299, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨184187, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨184901, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨185819, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨186647, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨187631, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨188831, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨189251, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨190367, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨191141, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨192191, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨192887, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨193601, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨194681, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨195539, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨196277, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨197159, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨198221, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨198941, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨199811, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨200867, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨201767, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨202637, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨203417, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨204329, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨205211, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨206177, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨207197, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨207971, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨208889, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨209819, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨210809, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨211661, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨212669, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨213611, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨214481, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨215351, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨216317, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨217199, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨218417, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨219311, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨219977, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨220901, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨221951, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨222791, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨223757, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨224909, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨225749, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨226817, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨227531, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨228509, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨229547, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨230561, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨231431, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨232409, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem band3 (n : ℕ) (hlo : 482 < n) (hhi : n ≤ 602) :
    ∃ p ∈ Ioo (n ^ 2) ((n + 1) ^ 2), p.Prime ∧ (p + 2).Prime ∧ p + 2 < (n + 1) ^ 2 := by
  interval_cases n
  · refine ⟨233327, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨234317, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨235241, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨236207, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨237689, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨238157, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨239231, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨240257, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨241259, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨242171, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨243119, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨244157, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨245129, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨246119, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨247067, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨248117, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨249131, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨250049, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨251057, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨252827, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨253157, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨254039, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨255179, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨256187, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨257219, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨258107, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨259121, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨260189, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨261167, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨262151, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨263267, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨264527, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨265247, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨266291, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨267299, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨268517, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨269387, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨270461, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨271499, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨272537, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨273641, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨274709, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨275921, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨276779, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨277787, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨278807, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨280097, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨281189, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨282089, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨283097, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨284129, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨285281, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨286367, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨287501, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨288527, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨289841, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨290531, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨291647, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨292709, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨293861, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨294947, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨295949, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨297467, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨298157, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨299357, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨300317, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨301487, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨302579, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨303617, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨304847, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨306167, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨306947, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨308291, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨309269, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨310361, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨311537, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨312551, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨313637, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨314777, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨315881, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨317087, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨318179, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨319439, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨320387, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨321569, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨322631, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨323801, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨324977, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨326099, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨327209, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨328331, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨329627, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨330641, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨331841, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨332987, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨334331, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨335381, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨336527, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨337607, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨339137, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨340061, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨341057, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨342239, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨343529, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨344681, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨345887, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨346961, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨348239, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨349379, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨350561, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨351731, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨352907, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨354041, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨355361, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨356441, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨357611, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨358859, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨360089, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨361211, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨362429, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem band4 (n : ℕ) (hlo : 602 < n) (hhi : n ≤ 722) :
    ∃ p ∈ Ioo (n ^ 2) ((n + 1) ^ 2), p.Prime ∧ (p + 2).Prime ∧ p + 2 < (n + 1) ^ 2 := by
  interval_cases n
  · refine ⟨363887, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨364919, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨366029, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨367259, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨368651, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨369791, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨371027, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨372269, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨373361, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨374639, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨375899, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨377171, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨378239, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨379499, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨380837, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨381989, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨383219, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨384479, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨385661, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨386987, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨388181, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨389399, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨390671, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨391889, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨393299, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨394409, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨395849, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨397151, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨398339, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨399491, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨400721, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨401957, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨403241, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨404531, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨405827, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨407177, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨408431, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨409691, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨410999, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨412187, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨413681, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨414767, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨416147, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨417377, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨418631, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨419927, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨421469, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨422549, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨423989, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨425147, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨426551, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨427787, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨429137, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨430511, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨431657, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨433049, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨434387, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨435647, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨437111, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨438521, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨440177, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨440939, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨442397, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨443561, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨445019, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨446261, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨447569, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨448997, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨450257, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨451667, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨453197, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨454451, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨455681, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨457001, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨458399, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨460079, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨461051, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨462419, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨463829, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨465161, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨466649, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨467867, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨469367, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨470597, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨472247, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨473351, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨474809, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨476477, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨477551, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨479027, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨480341, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨481697, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨483209, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨484457, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨485831, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨487211, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨488639, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨490001, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨491501, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨493109, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨494267, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨495617, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨497111, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨498467, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨500111, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨501341, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨502769, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨504149, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨505691, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨507077, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨508577, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨509909, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨511631, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨512711, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨514247, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨515651, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨516977, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨518429, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨519917, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨521357, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem band5 (n : ℕ) (hlo : 722 < n) (hhi : n ≤ 842) :
    ∃ p ∈ Ioo (n ^ 2) ((n + 1) ^ 2), p.Prime ∧ (p + 2).Prime ∧ p + 2 < (n + 1) ^ 2 := by
  interval_cases n
  · refine ⟨522761, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨524201, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨525869, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨527159, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨528629, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨530249, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨531569, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨532949, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨534629, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨535859, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨537401, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨538799, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨540269, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨541991, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨543287, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨544721, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨546149, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨547661, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨549089, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨550607, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨552089, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨553589, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨555041, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨556607, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨558251, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨559511, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨561059, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨562517, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨564059, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨565517, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨567011, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨569081, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨570041, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨571601, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨573107, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨574619, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨576221, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨577637, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨579197, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨580691, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨582221, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨583859, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨585269, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨586811, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨588359, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨589859, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨591599, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨593081, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨594467, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨596081, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨597671, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨599147, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨600701, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨602267, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨603791, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨605411, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨606959, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨608429, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨609989, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨611549, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨613097, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨614657, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨616391, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨618029, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨619739, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨621029, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨622547, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨624311, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨625697, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨627269, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨628937, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨630521, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨632081, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨633791, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨635249, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨636917, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨638717, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨640007, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨641747, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨643301, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨644867, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨646421, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨648059, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨649769, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨651437, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨652931, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨654527, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨656321, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨657929, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨659609, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨661091, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨662771, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨664271, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨665921, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨667547, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨669287, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨671159, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨672641, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨674057, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨675839, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨677459, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨679037, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨680879, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨682289, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨684119, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨686009, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨687341, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨689459, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨690719, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨692297, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨694079, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨695687, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨697259, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨699287, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨700571, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨702281, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨704027, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨705779, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨707429, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨708989, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem band6 (n : ℕ) (hlo : 842 < n) (hhi : n ≤ 962) :
    ∃ p ∈ Ioo (n ^ 2) ((n + 1) ^ 2), p.Prime ∧ (p + 2).Prime ∧ p + 2 < (n + 1) ^ 2 := by
  interval_cases n
  · refine ⟨710777, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨712427, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨714479, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨715877, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨717527, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨719177, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨720899, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨722537, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨724517, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨725981, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨727877, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨729329, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨731189, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨732827, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨734471, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨736247, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨737927, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨739601, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨741341, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨743129, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨745187, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨746507, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨748271, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨750119, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨752201, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨753437, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨755171, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨757109, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨758711, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨760619, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨762239, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨764051, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨765857, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨767537, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨769259, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨770927, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨772661, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨774797, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨776177, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨777977, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨779747, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨781481, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨783257, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨785219, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨786887, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨788561, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨790331, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨792107, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨793979, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨795761, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨797507, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨799301, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨801077, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨802829, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨804611, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨806579, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨808307, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨810149, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨811931, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨814061, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨815411, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨817277, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨819029, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨820907, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨822671, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨824669, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨826349, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨828131, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨830309, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨831911, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨833711, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨835451, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨837377, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨839351, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨840941, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨843179, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨844601, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨846401, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨848591, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨850271, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨852011, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨853901, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨855719, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨857567, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨859361, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨861437, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨863537, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨865001, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨866849, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨868739, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨870641, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨872381, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨874301, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨876191, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨878021, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨879917, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨881897, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨883697, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨885551, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨887399, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨889349, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨891377, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨893117, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨895007, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨897101, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨899159, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨900671, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨902597, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨904511, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨906329, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨908417, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨910139, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨912047, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨914189, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨915917, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨917771, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨919691, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨921749, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨923579, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨925499, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem band7 (n : ℕ) (hlo : 962 < n) (hhi : n ≤ 1082) :
    ∃ p ∈ Ioo (n ^ 2) ((n + 1) ^ 2), p.Prime ∧ (p + 2).Prime ∧ p + 2 < (n + 1) ^ 2 := by
  interval_cases n
  · refine ⟨927629, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨929417, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨931571, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨933551, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨935147, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨937031, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨938981, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨941009, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨942857, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨944897, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨946859, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨948797, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨950837, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨952667, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨954827, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨956951, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨958499, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨960497, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨962459, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨964499, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨966377, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨968501, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨970259, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨972197, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨974177, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨976301, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨978149, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨980489, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨982097, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨984119, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨986147, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨988067, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨990179, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨992021, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨994067, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨996167, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨998027, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1000037, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1002149, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1004117, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1006151, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1008041, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1010081, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1012259, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1014197, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1016201, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1018649, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1020707, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1022249, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1024319, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1026197, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1028327, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1030439, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1032347, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1034357, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1036349, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1038599, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1040447, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1042607, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1044737, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1046597, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1048889, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1050737, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1052801, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1055141, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1057181, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1058999, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1060991, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1062977, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1065089, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1067327, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1069217, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1071227, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1073351, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1075619, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1077539, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1079669, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1081679, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1083911, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1086089, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1088159, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1089941, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1092041, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1094129, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1096349, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1098311, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1100441, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1102679, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1104659, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1106837, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1108817, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1110917, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1113197, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1115237, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1117307, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1119527, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1121831, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1123667, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1125911, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1127981, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1130429, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1132139, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1134239, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1136459, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1138589, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1140677, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1142969, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1144901, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1147187, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1149191, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1151399, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1153751, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1155629, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1157831, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1160039, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1162277, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1164431, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1166411, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1168619, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1170779, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem band8 (n : ℕ) (hlo : 1082 < n) (hhi : n ≤ 1202) :
    ∃ p ∈ Ioo (n ^ 2) ((n + 1) ^ 2), p.Prime ∧ (p + 2).Prime ∧ p + 2 < (n + 1) ^ 2 := by
  interval_cases n
  · refine ⟨1172957, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1175351, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1177541, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1179419, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1181699, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1183769, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1185929, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1188149, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1190489, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1192559, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1194731, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1196861, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1199087, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1201307, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1203689, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1205627, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1207979, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1210019, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1212437, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1214639, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1216847, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1218911, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1221221, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1223279, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1225577, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1227701, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1229939, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1232351, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1234349, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1236659, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1238999, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1241159, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1243271, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1245527, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1247759, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1250021, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1252217, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1254467, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1256819, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1259051, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1261259, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1263461, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1265777, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1268051, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1270559, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1272629, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1274771, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1276967, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1279181, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1281431, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1283717, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1286147, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1288247, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1290629, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1292999, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1295069, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1297367, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1299917, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1301939, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1304207, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1306517, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1308917, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1311029, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1313357, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1315889, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1318409, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1320377, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1322591, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1324949, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1327199, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1329437, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1331921, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1334117, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1336337, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1338749, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1341017, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1343387, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1345649, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1348379, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1350317, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1352597, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1354937, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1357427, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1359731, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1361957, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1364327, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1366661, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1369019, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1371581, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1373849, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1375949, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1378337, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1380677, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1382987, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1385387, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1387781, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1390157, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1392449, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1394891, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1397159, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1399547, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1401977, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1404287, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1406771, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1408991, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1411427, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1413749, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1416197, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1418567, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1420919, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1423319, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1425881, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1428197, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1430711, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1433057, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1435457, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1437851, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1440209, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1442921, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1444901, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem band9 (n : ℕ) (hlo : 1202 < n) (hhi : n ≤ 1322) :
    ∃ p ∈ Ioo (n ^ 2) ((n + 1) ^ 2), p.Prime ∧ (p + 2).Prime ∧ p + 2 < (n + 1) ^ 2 := by
  interval_cases n
  · refine ⟨1447217, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1449647, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1452221, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1454441, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1456919, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1459427, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1461701, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1464101, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1466657, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1468967, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1471409, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1473959, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1476401, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1478837, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1481537, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1483631, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1486139, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1488761, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1490999, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1493291, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1495829, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1498349, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1500647, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1503317, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1505657, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1508249, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1510679, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1513019, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1515719, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1517939, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1520339, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1522769, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1525331, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1527791, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1530227, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1533107, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1535291, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1537799, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1540151, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1542689, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1545239, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1547591, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1550051, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1552541, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1555157, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1557707, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1560047, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1562591, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1565189, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1567901, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1570097, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1572587, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1575029, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1577657, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1580417, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1582577, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1585289, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1587737, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1590131, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1592777, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1595309, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1597721, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1600241, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1602827, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1605419, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1607831, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1610429, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1612997, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1615499, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1618049, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1620569, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1623161, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1625717, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1628381, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1630841, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1633319, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1635971, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1638797, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1641089, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1643597, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1646147, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1649099, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1651409, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1653917, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1656647, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1659101, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1661831, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1664459, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1666727, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1669469, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1672079, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1674557, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1677197, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1679681, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1682249, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1685111, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1687451, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1690079, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1692827, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1695347, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1697867, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1700591, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1703267, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1705817, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1708409, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1710869, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1713557, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1716107, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1718747, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1721507, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1724027, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1726601, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1729307, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1731929, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1734737, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1737401, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1739867, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1742537, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1745111, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1747721, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem band10 (n : ℕ) (hlo : 1322 < n) (hhi : n ≤ 1442) :
    ∃ p ∈ Ioo (n ^ 2) ((n + 1) ^ 2), p.Prime ∧ (p + 2).Prime ∧ p + 2 < (n + 1) ^ 2 := by
  interval_cases n
  · refine ⟨1750379, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1752977, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1755821, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1758389, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1761101, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1763717, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1766459, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1769099, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1771877, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1774301, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1777079, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1779647, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1782239, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1785101, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1787699, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1790291, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1792979, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1795601, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1798427, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1801361, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1803677, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1806839, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1809167, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1812059, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1814429, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1817267, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1819841, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1822547, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1825331, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1828271, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1830887, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1833317, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1836059, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1838741, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1841639, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1844567, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1847357, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1849721, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1852427, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1855097, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1857929, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1860569, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1863269, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1865957, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1868717, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1871447, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1874207, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1876949, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1879847, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1882457, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1885151, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1888121, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1890641, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1893467, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1896149, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1899047, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1901717, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1904471, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1907231, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1909949, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1912739, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1915469, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1918517, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1921481, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1923791, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1926569, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1929329, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1932107, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1935047, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1937729, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1940597, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1943237, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1946171, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1948907, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1951949, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1954487, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1957301, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1960199, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1962809, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1965629, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1968539, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1971251, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1974647, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1976927, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1979891, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1982609, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1985591, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1988219, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1991279, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1993757, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1996721, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨1999511, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2002331, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2005181, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2007911, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2010971, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2013617, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2016401, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2019401, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2022101, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2025251, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2027897, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2030657, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2033531, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2036339, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2039351, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2042399, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2044919, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2047811, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2050817, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2053619, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2056751, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2059271, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2062199, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2065571, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2067851, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2070797, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2073647, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2076617, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2079401, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem band11 (n : ℕ) (hlo : 1442 < n) (hhi : n ≤ 1562) :
    ∃ p ∈ Ioo (n ^ 2) ((n + 1) ^ 2), p.Prime ∧ (p + 2).Prime ∧ p + 2 < (n + 1) ^ 2 := by
  interval_cases n
  · refine ⟨2082497, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2085227, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2088131, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2091149, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2094107, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2096789, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2099939, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2102531, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2105417, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2108549, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2111309, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2114249, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2117039, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2119937, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2122961, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2126027, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2128781, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2131601, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2134961, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2137547, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2140601, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2143481, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2146691, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2149247, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2152229, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2155271, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2158181, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2161127, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2163881, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2166917, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2170109, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2172827, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2175659, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2178641, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2181539, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2184647, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2187959, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2190479, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2193419, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2196539, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2199311, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2202311, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2205449, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2208257, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2211257, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2214269, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2217491, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2220527, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2223161, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2226149, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2229119, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2232509, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2235047, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2238161, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2241011, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2244257, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2247101, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2250041, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2253257, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2256029, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2259029, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2262641, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2265269, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2268197, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2271161, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2274269, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2277551, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2280167, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2283137, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2286197, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2289179, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2292359, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2295479, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2298311, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2301491, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2304689, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2307449, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2310479, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2313539, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2317121, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2320361, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2322629, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2326019, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2328761, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2331779, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2334947, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2337869, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2341217, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2344259, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2347151, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2350217, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2353499, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2356349, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2359391, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2362571, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2365457, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2368577, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2371709, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2375039, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2377787, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2381081, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2384381, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2387039, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2390429, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2393759, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2396309, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2399477, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2402789, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2405747, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2408759, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2411867, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2414981, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2418077, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2421281, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2424491, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2427461, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2430731, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2434049, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2436977, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2439989, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem band12 (n : ℕ) (hlo : 1562 < n) (hhi : n ≤ 1682) :
    ∃ p ∈ Ioo (n ^ 2) ((n + 1) ^ 2), p.Prime ∧ (p + 2).Prime ∧ p + 2 < (n + 1) ^ 2 := by
  interval_cases n
  · refine ⟨2443031, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2446097, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2449439, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2452517, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2455511, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2458661, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2461871, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2464919, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2468099, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2471321, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2474711, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2477609, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2480717, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2483867, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2486969, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2490659, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2493329, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2496491, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2499641, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2502779, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2505989, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2509061, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2512511, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2515451, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2518727, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2521919, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2524937, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2528231, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2531369, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2534501, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2538059, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2540981, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2544131, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2547581, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2550467, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2553869, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2557169, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2560169, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2563367, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2566517, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2569739, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2572937, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2576219, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2579387, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2582609, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2585837, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2588897, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2592521, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2595629, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2598599, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2602007, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2605019, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2608349, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2611667, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2614697, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2618261, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2621369, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2624561, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2627699, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2630921, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2634629, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2637539, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2640707, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2644091, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2647157, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2650577, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2653697, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2656919, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2660351, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2663429, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2666747, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2670719, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2673257, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2676719, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2679869, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2683061, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2686667, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2689649, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2693057, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2696921, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2699621, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2702837, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2706059, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2709359, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2712767, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2715929, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2719391, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2722799, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2725817, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2729117, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2732489, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2735921, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2739239, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2742407, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2745929, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2748971, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2752637, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2755661, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2759171, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2762759, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2765837, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2768957, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2772569, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2775611, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2778911, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2782691, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2785577, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2789117, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2792399, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2796221, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2799131, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2802311, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2806121, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2809271, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2812421, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2815739, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2819051, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2822711, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2825819, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2829569, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem band13 (n : ℕ) (hlo : 1682 < n) (hhi : n ≤ 1802) :
    ∃ p ∈ Ioo (n ^ 2) ((n + 1) ^ 2), p.Prime ∧ (p + 2).Prime ∧ p + 2 < (n + 1) ^ 2 := by
  interval_cases n
  · refine ⟨2832629, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2836079, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2839469, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2842727, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2845979, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2849477, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2852807, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2856377, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2859977, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2862929, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2866439, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2870471, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2873177, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2876507, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2879909, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2883467, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2886899, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2890001, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2893481, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2896847, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2900309, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2903669, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2907059, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2910461, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2914487, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2917307, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2920691, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2924189, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2927591, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2931041, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2934509, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2938079, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2941451, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2944679, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2948159, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2951537, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2955101, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2958479, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2961899, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2965379, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2968781, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2972447, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2975879, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2979311, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2982557, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2986349, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2989619, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2992907, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2996561, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨2999831, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3003389, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3006761, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3010457, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3014189, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3017249, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3020651, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3024191, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3028031, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3031529, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3034709, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3038129, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3041669, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3045041, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3048599, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3052211, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3055601, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3059009, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3062879, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3066251, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3069929, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3073067, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3076751, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3080807, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3083711, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3087059, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3090779, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3094241, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3097907, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3101141, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3104669, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3108317, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3112091, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3115379, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3118847, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3122489, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3125831, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3129461, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3132977, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3136631, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3139991, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3143549, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3147239, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3151607, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3154337, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3157991, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3161297, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3164921, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3168617, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3172019, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3175559, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3179387, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3182657, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3186347, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3190049, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3193469, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3196979, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3200579, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3204137, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3207689, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3211289, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3214877, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3218471, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3222209, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3225791, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3229241, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3232961, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3236411, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3240161, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3243839, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3247337, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem band14 (n : ℕ) (hlo : 1802 < n) (hhi : n ≤ 1922) :
    ∃ p ∈ Ioo (n ^ 2) ((n + 1) ^ 2), p.Prime ∧ (p + 2).Prime ∧ p + 2 < (n + 1) ^ 2 := by
  interval_cases n
  · refine ⟨3250991, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3254441, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3258089, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3261827, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3265439, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3268961, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3272837, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3276107, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3280229, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3283529, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3286991, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3290687, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3294299, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3297857, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3301511, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3305147, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3308951, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3312599, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3316067, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3319829, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3323561, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3327089, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3330959, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3334337, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3338117, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3341879, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3345491, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3349037, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3352709, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3356237, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3359987, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3363641, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3367367, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3371297, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3374729, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3378449, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3382229, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3385841, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3389369, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3393107, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3397001, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3400469, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3404081, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3407771, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3411671, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3415427, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3418859, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3422519, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3426359, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3430631, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3434129, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3437429, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3441041, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3444899, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3448799, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3452957, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3455939, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3459749, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3463511, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3467117, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3471527, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3474641, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3478469, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3481967, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3486017, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3489587, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3493289, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3496937, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3500687, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3504437, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3508277, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3511967, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3515669, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3519377, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3523307, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3526931, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3530669, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3534467, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3538187, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3542051, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3545699, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3549647, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3553241, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3557039, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3560831, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3564551, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3568781, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3572417, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3575909, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3579767, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3583667, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3587249, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3591167, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3594959, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3598841, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3602591, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3606287, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3610109, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3613991, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3617609, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3621461, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3625577, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3629027, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3632987, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3636779, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3640589, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3644657, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3648647, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3652151, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3655877, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3659627, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3663419, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3667721, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3671069, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3674927, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3678821, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3683411, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3686477, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3690257, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3694109, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem band15 (n : ℕ) (hlo : 1922 < n) (hhi : n ≤ 2042) :
    ∃ p ∈ Ioo (n ^ 2) ((n + 1) ^ 2), p.Prime ∧ (p + 2).Prime ∧ p + 2 < (n + 1) ^ 2 := by
  interval_cases n
  · refine ⟨3698117, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3701807, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3705839, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3709499, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3713441, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3717317, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3721049, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3724937, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3728861, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3732917, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3736541, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3740909, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3744941, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3748139, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3752237, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3756209, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3759779, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3763811, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3767549, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3771749, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3775361, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3779159, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3783047, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3787319, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3790991, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3794771, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3798629, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3802529, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3806639, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3810419, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3814337, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3818291, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3822029, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3825947, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3830147, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3833897, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3837737, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3841679, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3845537, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3849581, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3853427, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3857309, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3861461, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3865229, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3869111, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3873629, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3877061, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3881027, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3885017, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3888887, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3892751, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3896999, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3900929, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3904757, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3908537, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3912509, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3916637, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3920429, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3924449, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3928451, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3932657, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3936587, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3940247, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3944249, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3948281, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3952217, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3956219, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3960401, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3964397, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3968201, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3972341, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3976097, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3980069, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3984131, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3988247, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3992081, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨3996077, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨4000037, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨4004087, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨4008089, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨4012067, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨4016039, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨4020221, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨4024037, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨4028177, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨4032401, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨4036091, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨4040159, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨4044329, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨4048241, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨4052471, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨4056527, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨4060289, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨4064327, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨4068329, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨4072457, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨4076381, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨4080449, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨4084517, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨4089269, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨4092677, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨4096877, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨4100729, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨4104851, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨4108889, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨4113059, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨4116989, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨4120937, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨4125419, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨4129031, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨4133147, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨4137179, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨4141307, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨4145639, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨4149557, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨4153517, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨4157729, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨4161629, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨4165949, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨4169951, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem band16 (n : ℕ) (hlo : 2042 < n) (hhi : n < 2048) :
    ∃ p ∈ Ioo (n ^ 2) ((n + 1) ^ 2), p.Prime ∧ (p + 2).Prime ∧ p + 2 < (n + 1) ^ 2 := by
  interval_cases n
  · refine ⟨4174271, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨4178129, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨4182047, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨4186151, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num
  · refine ⟨4190369, ?_⟩
    simp only [Finset.mem_Ioo]
    norm_num

end OMA.Helpers.A91591

open OMA.Helpers.A91591 in
theorem OMA.solution : OMA.R_OeisA91591_conjecture_R2.H1 := by
  intro n hlo hhi
  by_cases h0 : n ≤ 242
  · exact band0 n hlo h0
  by_cases h1 : n ≤ 362
  · exact band1 n (Nat.lt_of_not_ge h0) h1
  by_cases h2 : n ≤ 482
  · exact band2 n (Nat.lt_of_not_ge h1) h2
  by_cases h3 : n ≤ 602
  · exact band3 n (Nat.lt_of_not_ge h2) h3
  by_cases h4 : n ≤ 722
  · exact band4 n (Nat.lt_of_not_ge h3) h4
  by_cases h5 : n ≤ 842
  · exact band5 n (Nat.lt_of_not_ge h4) h5
  by_cases h6 : n ≤ 962
  · exact band6 n (Nat.lt_of_not_ge h5) h6
  by_cases h7 : n ≤ 1082
  · exact band7 n (Nat.lt_of_not_ge h6) h7
  by_cases h8 : n ≤ 1202
  · exact band8 n (Nat.lt_of_not_ge h7) h8
  by_cases h9 : n ≤ 1322
  · exact band9 n (Nat.lt_of_not_ge h8) h9
  by_cases h10 : n ≤ 1442
  · exact band10 n (Nat.lt_of_not_ge h9) h10
  by_cases h11 : n ≤ 1562
  · exact band11 n (Nat.lt_of_not_ge h10) h11
  by_cases h12 : n ≤ 1682
  · exact band12 n (Nat.lt_of_not_ge h11) h12
  by_cases h13 : n ≤ 1802
  · exact band13 n (Nat.lt_of_not_ge h12) h13
  by_cases h14 : n ≤ 1922
  · exact band14 n (Nat.lt_of_not_ge h13) h14
  by_cases h15 : n ≤ 2042
  · exact band15 n (Nat.lt_of_not_ge h14) h15
  exact band16 n (Nat.lt_of_not_ge h15) hhi
