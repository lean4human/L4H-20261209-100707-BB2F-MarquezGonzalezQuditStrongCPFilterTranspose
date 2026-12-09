-- trureturing-ref: 535a61d9363636db5c5fc9d172ae6101e76f057a
import Target
import D5.S3.Quantum.QuantumChannels.CPFilterTransposeRefutation

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have qutrit := h 3 (by decide)
  change D5.S3.Quantum.QuantumChannels.CPFilterTransposeRefutation.claim at qutrit
  exact D5.S3.Quantum.QuantumChannels.CPFilterTransposeRefutation.result qutrit
